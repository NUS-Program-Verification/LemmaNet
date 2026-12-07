#!/usr/bin/env python3
"""
Automated Coq proof validation - 2 steps:
1. Generate initial Coq goal and proof from source code
2. Generate helper lemmas based on WP goal

Check generated declarations in the VC environment before the target theorem.
"""

import sys
import os
import re
import json
from pathlib import Path
from typing import Tuple, Dict, Optional

import litellm

litellm.drop_params = True  # drop unsupported params e.g. temperature


sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proof-search"))
from lemma_checker import LemmaChecker


# Declaration rules for the LLM; _classify enforces them.
PROMPT_RULES = """Your declarations are checked after the VC environment and previously accepted declarations, before the target theorem.
The checker rejects unsupported declarations and changes to the target theorem's elaborated type.

Environment
- Reuse definitions and imports already in the VC.
- Do not add assumptions: Parameter, Axiom, Hypothesis, Variable, Conjecture, or Context.
- Do not add imports, sections, modules, or includes.
- Do not change options, scopes, notations, argument settings, opacity, transparency, or strategies.

Declarations
- You may add definitions, fixpoints, cofixpoints, inductives, records, proved lemmas and examples, and new Ltac definitions.
- Do not use Program, typeclasses, instances, coercions, canonical structures, or mutual declarations.
- Every declared name must be new, including Ltac names. Do not redefine an existing tactic with ::=.
- The only allowed hints are #[export] Hint Resolve and #[export] Hint Rewrite.
- Print, Search, Check, Locate, Show, and similar queries are ignored by the checker.

Proofs
- Do not restate or prove the target theorem, and do not use its name.
- End each proof with Qed. or Defined.; do not use admit, Admitted, or Abort.
"""


class GPTClient:
    """LiteLLM API client with message threading and token tracking."""
    
    def __init__(self, api_key: Optional[str] = None, model: Optional[str] = None,
                 api_base: Optional[str] = None):
        raw_model = model or os.getenv("LLM_MODEL", "openai/gpt-5.2-2025-12-11")
        # Normalize with provider prefix. Default to OpenAI, matching proof-search.
        self.model = raw_model if '/' in raw_model else f'openai/{raw_model}'
        self.api_key = api_key
        self.api_base = api_base
        self.messages = []
        
        # Token usage tracking
        self.total_prompt_tokens = 0
        self.total_completion_tokens = 0
        self.total_tokens = 0
        self.api_calls = 0
        
        # Initialize with system message
        system_msg = "You are an expert in Rocq theorem proving and Frama-C/WP verification. Generate valid Rocq 9.0 code that compiles with coqc."
        self.messages.append({"role": "system", "content": system_msg})
    
    def generate(self, prompt: str) -> str:
        """
        Generate response from prompt, maintaining conversation history.
        Each call adds to the message thread and tracks token usage.
        """
        # Add user message to thread
        self.messages.append({"role": "user", "content": prompt})
        
        # Generate response with full conversation history.
        api_params = {
            "model": self.model,
            "messages": self.messages,
            "temperature": 0.0,
        }
        if self.api_key:
            api_params["api_key"] = self.api_key
        if self.api_base:
            api_params["api_base"] = self.api_base

        response = litellm.completion(**api_params)
        
        # Track token usage
        if response.usage:
            prompt_tokens = getattr(response.usage, "prompt_tokens", 0) or 0
            completion_tokens = getattr(response.usage, "completion_tokens", 0) or 0
            total_tokens = getattr(response.usage, "total_tokens", None)
            if total_tokens is None:
                total_tokens = prompt_tokens + completion_tokens
            self.total_prompt_tokens += prompt_tokens
            self.total_completion_tokens += completion_tokens
            self.total_tokens += total_tokens
        self.api_calls += 1
        
        assistant_response = response.choices[0].message.content or ""
        
        # Add assistant response to thread
        self.messages.append({"role": "assistant", "content": assistant_response})
        
        return assistant_response
    
    def get_conversation_length(self) -> int:
        """Get number of messages in conversation."""
        return len(self.messages)
    
    def get_token_stats(self) -> Dict:
        """Get token usage statistics."""
        return {
            'prompt_tokens': self.total_prompt_tokens,
            'completion_tokens': self.total_completion_tokens,
            'total_tokens': self.total_tokens,
            'api_calls': self.api_calls
        }


class ProofValidator:
    """Generate helper declarations and validate them inside the target VC."""
    
    MAX_ATTEMPTS = 5
    COQ_VERSION = "9.0.0"
    
    def __init__(self, output_dir: str, gpt_client: GPTClient, env: LemmaChecker, context: str):
        self.output_dir = Path(output_dir)
        self.output_dir.mkdir(parents=True, exist_ok=True)
        self.gpt = gpt_client
        self.log_buffer = []
        self.env = env
        self.context = context  # Dependency context shown to the LLM.
        self.accepted = []
    
    def log(self, msg: str):
        """Log message."""
        self.log_buffer.append(msg)
        print(msg)
    
    def save_log(self, filename: str):
        """Save log to file."""
        (self.output_dir / filename).write_text('\n'.join(self.log_buffer))
    
    def extract_coq_code(self, response: str) -> str:
        """
        Extract pure Coq code from GPT response.
        Handles explanatory text, markdown blocks, various formats.
        """
        # Try markdown code blocks first (case-insensitive for Coq/coq)
        matches = re.findall(r'```(?:coq|Coq|rocq)?\s*\n(.*?)```', response, re.DOTALL | re.IGNORECASE)
        if matches:
            return max(matches, key=len).strip()

        return response.strip()
    
    def check_coq_code(self, coq_code: str, step_name: str) -> Tuple[bool, str]:
        """Check candidate declarations in the VC and retain accepted ones."""
        report = self.env.check(coq_code)
        self.log(f"Check: {json.dumps(report.summary())}")
        for decl in self.env.accept(report):
            self.accepted.append({"step": step_name, "names": decl.names, "kind": decl.kind,
                                  "status": decl.status, "text": decl.text, "original": decl.original})
        rejected = not report.theorem_unchanged or any(
            not decl.accepted and decl.status != "ignored" for decl in report.results)
        return (not rejected, report.feedback())
    
    def generate_with_retry(self, initial_prompt: str, output_file: Path, step_name: str, 
                           return_response: bool = False) -> Tuple[str, str]:
        """
        Generate Coq code with automatic retry on compilation errors.
        Maintains conversation thread across retries.
        
        Args:
            initial_prompt: The initial prompt to GPT
            output_file: Where to save the generated code
            step_name: Name of the step (for logging)
            return_response: If True, return (file_path, response), else (file_path, "")
            
        Returns:
            (file_path, final_response) tuple
        """
        current_prompt = initial_prompt
        
        for attempt in range(1, self.MAX_ATTEMPTS + 1):
            self.log(f"\n--- {step_name} ATTEMPT {attempt}/{self.MAX_ATTEMPTS} ---")
            self.log(f"Conversation messages: {self.gpt.get_conversation_length()}")
            self.log(f"Prompt:\n{current_prompt}\n")
            
            response = self.gpt.generate(current_prompt)
            self.log(f"Response:\n{response}\n")
            
            coq_code = self.extract_coq_code(response)
            
            # Each check includes declarations accepted in earlier attempts.
            success, compile_error = self.check_coq_code(coq_code, step_name)
            accepted = [u["text"] for u in self.accepted if u["step"] == step_name]
            output_file.write_text("\n\n".join(accepted) + "\n")
            self.log(f"Generated: {output_file.name} ({len(accepted)} accepted declarations)")
            
            if success:
                self.log(f"{step_name} successful on attempt {attempt}")
                return (str(output_file), response if return_response else "")
            
            # Failed - log error
            self.log(f"Compilation failed:\n{compile_error}")
            
            if attempt == self.MAX_ATTEMPTS:
                raise Exception(f"{step_name} FAILED: No compilable code after {self.MAX_ATTEMPTS} attempts")
            
            # Create fix prompt for next attempt
            current_prompt = f"""The previous Coq code had compilation errors. Fix them.

PREVIOUS CODE:
{coq_code}

COMPILATION ERROR:
{compile_error}

Fix the reported errors so the requested declarations pass the VC check.
Unlisted declarations and `Admitted` lemmas are already accepted, do not repeat them.
Provide corrected versions of the listed ones only.
If you are not able to resolve the errors, try to reduce the code to minimal working lemmas/proofs.

Common errors:
- Invalid Coq syntax (e.g. no ACSL syntax such as \\forall or \\separated)
- Incorrect function application: f x y (NOT f(x,y))

{PROMPT_RULES}

Provide ONLY the corrected Coq code."""
    
    def generate_initial_proof(self, source_code: str, name: str) -> str:
        """
        Step 1: Generate simplified initial proof.
        """
        self.log("\n" + "="*80)
        self.log("STEP 1: Generate Initial Proof")
        self.log("="*80)
        
        prompt = f"""Please analyze the annotated source code and encode the property to prove as a Coq goal.

{source_code}

The VC that Frama-C/WP generated for this property ends with this theorem:

{self.env.target_statement}

{self.context}

YOUR TASK:
Write a Rocq {self.COQ_VERSION} .v file with a proved goal that captures what the annotation states.

CRITICAL REQUIREMENTS FOR ROCQ {self.COQ_VERSION}:
- Focus only on the highlighted property to prove
- Use ONLY valid Coq syntax (NO ACSL: no \\forall integer, \\separated, \\valid, array[i])
- Proper Coq function application: "f x y z" NOT "f(x, y, z)"
- Each declaration MUST pass the VC check.

{PROMPT_RULES}

Provide ONLY the complete Coq .v file code."""
        
        file_path, _ = self.generate_with_retry(
            prompt,
            self.output_dir / f"ghost_vc.v",
            "STEP 1",
            return_response=False
        )
        return file_path
    
    def generate_helper_lemmas(self, wp_goal: str, name: str, success: bool) -> Tuple[str, str]:
        """
        Step 2: Generate helper lemmas.
        """
        self.log("\n" + "="*80)
        self.log("STEP 2: Generate Helper Lemmas")
        self.log("="*80)
        
        if success:
            prompt = "The Coq code compiled successfully: Coq lemma proved! "
        else:
            prompt = "Max attempts reached: Coq lemma is not proved! "
        
        prompt += f"""Now I will provide you an *equivalent* Coq goal, that has been directly discharged from Frama-C/WP using the same annotation (provided earlier). Please analyze this theorem and the previous Coq lemma (with proof), and propose *strong enough helper lemmas* to help prove the WP goal. You don't need to prove the WP goal, just propose relevant helper lemmas that can be useful.

DISCHARGED WP GOAL FROM FRAMA-C:
{wp_goal}

YOUR TASK:
1. Study the WP goal carefully:
   - What the low-level encoding looks like
   - What makes the proof difficult
   - How to bridge this WP goal to the simpler Coq lemma

2. During proving, you may refer to the successfully compiled Coq code you already generated

3. Generate helper lemmas that:
   - Can be useful to prove the simplified Coq lemma
   - Bridge the gap between Frama-C/Why3 encoding and the simpler Coq lemma
   - Provide key insights/results that may make the WP goal easier to prove

CRITICAL REQUIREMENTS:
- Use ONLY valid Coq syntax
- You don't need to prove the WP goal yet
- For each helper lemma proposed, provide its proof 
- Helper lemmas can be very specific to the WP goal (e.g., using constants from it)
- Do NOT provide trivial helper lemmas like "forall P Q : Prop, P /\ Q -> P."

{PROMPT_RULES}

Provide ONLY the complete Coq .v file containing helper lemmas."""
        
        # Try to generate compilable helper lemmas
        code_compiled = False
        v2_file_path = str(self.output_dir / f"ghost_vc_helper_lemmas.v")
        
        try:
            v2_file_path, _ = self.generate_with_retry(
                prompt,
                self.output_dir / f"ghost_vc_helper_lemmas.v",
                "STEP 2 CODE",
                return_response=False
            )
            code_compiled = True
        except Exception as e:
            self.log(f"\nHelper lemmas did not compile after {self.MAX_ATTEMPTS} attempts")
            self.log("Proceeding to generate proof plan anyway...")
        
        # Always generate proof plan (even if code didn't compile)
        self.log("\n--- STEP 2: Requesting Proof Plan ---")
        
        plan_prompt = "The helper lemmas compiled successfully!\n" if code_compiled else "The helper lemmas did not compile, proceeding...\n"
        
        
        plan_prompt += """Now, provide a detailed step-by-step proof plan explaining how to use these helper lemmas to prove the original WP goal.

Your proof plan should:
- Explain the overall proof strategy
- Describe a step-by-step plan including where each helper lemma can be applied
- Identify any remaining challenges
- Be concise and to the point

Provide the proof plan in plain text."""
        
        self.log(f"Plan prompt:\n{plan_prompt}\n")
        plan_response = self.gpt.generate(plan_prompt)
        self.log(f"Plan response:\n{plan_response}\n")
        
        # Save proof plan
        proof_plan = re.sub(r'```.*?```', '', plan_response, flags=re.DOTALL).strip()
        
        plan_file = self.output_dir / f"proof_plan.txt"
        plan_file.write_text(proof_plan)
        self.log(f"Saved proof plan: {plan_file.name} ({len(proof_plan)} bytes)")
        
        # Raise exception after saving plan if code didn't compile
        if not code_compiled:
            raise Exception("STEP 2: Helper lemmas did not compile (proof plan saved)")
        
        return v2_file_path, str(plan_file)
    
    def run_validation(self, source_code: str, wp_goal: str, proof_name: str):
        """Run complete validation workflow."""
        self.log("\n" + "="*80)
        self.log("VALIDATION WORKFLOW")
        self.log("="*80)
        
        step1_failed = False
        step2_failed = False
        
        # Step 1: Try to generate initial proof
        try:
            v1_path = self.generate_initial_proof(source_code, proof_name)
            self.log("\nStep 1 completed successfully")
        except Exception as e:
            self.log(f"\nStep 1 failed after max retries: {e}")
            self.log("Continuing to Step 2 anyway...")
            step1_failed = True
        
        # Step 2: Always attempt, even if Step 1 failed
        try:
            v2_path, plan_path = self.generate_helper_lemmas(wp_goal, proof_name, not step1_failed)
            self.log("\nStep 2 completed successfully")
        except Exception as e:
            self.log(f"\nStep 2 failed: {e}")
            step2_failed = True
            
        # Always log and save token usage
        stats = self.gpt.get_token_stats()
        self.log("\n" + "="*80)
        self.log("TOKEN USAGE STATISTICS")
        self.log("="*80)
        self.log(f"API Calls: {stats['api_calls']}")
        self.log(f"Prompt Tokens: {stats['prompt_tokens']:,}")
        self.log(f"Completion Tokens: {stats['completion_tokens']:,}")
        self.log(f"Total Tokens: {stats['total_tokens']:,}")
        self.log("="*80)
        
        # Save token stats to separate file
        stats_file = self.output_dir / "token_usage.json"
        stats_file.write_text(json.dumps(stats, indent=2))

        record = {"vc": str(self.env.vc_path), "target": self.env.target_name, "declarations": self.accepted}
        (self.output_dir / "offline_lemmas.json").write_text(json.dumps(record, indent=2))
        
        self.save_log(f"ghost_vc_log.txt")
        
        if step1_failed and step2_failed:
            raise Exception("Both steps failed - no compilable code generated")
        elif step1_failed:
            raise Exception("Ghost VC not proved")
        elif step2_failed:
            raise Exception("Helper lemmas not generated")


def main():
    import argparse
    
    parser = argparse.ArgumentParser(description="Coq proof validation with LiteLLM")
    parser.add_argument('--source', required=True, help='Source file')
    parser.add_argument('--wp-goal', required=True, help='WP goal .v file')
    parser.add_argument('--base-name', default='proof', help='Output base name')
    parser.add_argument('--output-dir', default='.', help='Output directory')
    parser.add_argument('--api-key', help='LLM API key. LiteLLM can also read provider-specific environment variables.')
    parser.add_argument('--api-base', help='Optional LiteLLM API base URL')
    parser.add_argument('--model', help='LiteLLM model name. Defaults to LLM_MODEL or openai/gpt-5.2-2025-12-11')
    parser.add_argument('--config', help='Path to JSON config file with Coq library paths')
    try:
        args = parser.parse_args()
    except Exception as e:
        print(f"Error: {e}", file=sys.stderr)
        sys.exit(1)
    
    # Read inputs
    source_code = Path(args.source).read_text(errors='ignore')
    wp_goal_full = Path(args.wp_goal).read_text(errors='ignore')
    
    # Extract goal portion
    if '(* Why3 goal *)' in wp_goal_full:
        wp_goal = wp_goal_full.split('(* Why3 goal *)')[-1]
    elif 'Open Scope Z_scope.' in wp_goal_full:
        wp_goal = wp_goal_full.split('Open Scope Z_scope.')[-1]
    else:
        wp_goal = wp_goal_full
    
    # Run validation
    gpt = GPTClient(api_key=args.api_key, model=args.model, api_base=args.api_base)
    
    try:
        with LemmaChecker(args.wp_goal, config_path=args.config) as env:
            validator = ProofValidator(args.output_dir, gpt, env, env.llm_context().text())
            validator.run_validation(source_code, wp_goal, args.base_name)
    except Exception as e:
        print(f"\nFAILED: {e}", file=sys.stderr)
        print(f"Check: {args.output_dir}/{args.base_name}_log.txt", file=sys.stderr)
        sys.exit(1)


if __name__ == '__main__':
    main()
