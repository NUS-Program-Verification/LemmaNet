import os
import time
import json
import traceback
from dataclasses import dataclass
from typing import List, Dict, Any, Optional

import litellm
from litellm.exceptions import RateLimitError as LiteLLMRateLimitError

from agent.history_recorder import TacticHistoryManager
from agent.context_search import ContextSearch
from agent.rendering import (
    render_goals as render_state_goals,
    render_hypotheses as render_state_hypotheses,
    render_initial_context,
)
from backend.prover_backend import HelperLemmaSpec, ProofState, ProverBackend
from utils.logger import setup_logger, clean_ansi_codes
from utils.coq_utils import *

litellm.drop_params = True  # drop unsupported params e.g. temperature


@dataclass(frozen=True)
class BackendPromptProfile:
    """The wording a chat session needs to talk about one prover correctly.

    Native command syntax differs enough between provers that generic wording
    ("a tactic") would be too vague to be useful, so each field is spelled out
    per backend rather than templated. `query_help` and `tactic_examples` are
    the exact syntax validated in the Milestone 6 NTP4VC runs recorded in
    handoff.md.
    """

    display_name: str
    tactic_examples: str
    query_help: str
    unsound_examples: str
    helper_lemma_native: str


_ROCQ_PROFILE = BackendPromptProfile(
    display_name="Coq (8.18.0)",
    tactic_examples="'intros.', 'apply H.', 'reflexivity.'",
    query_help=(
        "- Search [identifier]: Find theorems about a specific identifier\n"
        "- Search ([pattern]): Find theorems matching a pattern. AVOID searching for "
        "patterns to match concrete values, and use placeholder variables instead "
        "(e.g., 'Search (lsl _ _)').\n"
        "- Print [identifier]: Show the definition of an identifier\n"
        "- Print Assumptions: Show all unproven assumptions\n"
        "- Check [term]: Show the type of a term or expression\n"
        "- About [identifier]: Show type, universe info, and transparency"
    ),
    unsound_examples="'admit' or similar tactics",
    helper_lemma_native="Coq's assert tactic",
)

_LEAN_PROFILE = BackendPromptProfile(
    display_name="Lean 4 (4.21.0)",
    tactic_examples="'intro h', 'constructor', 'exact h.2'",
    query_help=(
        "- Prefer exact?, apply?, and #check for focused, bounded searches.\n"
        "- exact? / apply?: Search for a term or tactic that closes the current goal.\n"
        "- #check [term]: Show the type of a term or expression; use "
        "'open Namespace in #check term' when a scoped name is needed.\n"
        "- #find [specific pattern]: Find declarations matching a constrained pattern. "
        "An open-ended #find pattern can be slow and may be rejected.\n"
        "- #print [identifier]: Show the definition of an identifier.\n"
        "- #print axioms [identifier]: List the axioms a proof depends on."
    ),
    unsound_examples="'sorry'",
    helper_lemma_native="Lean's have",
)

_ISABELLE_PROFILE = BackendPromptProfile(
    display_name="Isabelle/HOL (Isabelle2025-2)",
    tactic_examples="'apply (rule conjI)', 'apply auto', 'apply (simp add: fact0)'",
    query_help=(
        "- find_theorems \"[pattern]\": Find theorems matching a pattern, e.g. "
        "'find_theorems \"sorted (drop _ _)\"'\n"
        "- find_consts \"[type]\": Find constants of a given type\n"
        "- thm [identifier]: Show a fact's statement\n"
        "- print_statement [identifier]: Show a named theorem's full statement\n"
        "- term \"[expr]\": Type-check and elaborate a term\n"
        "- typ \"[type]\": Show a type"
    ),
    unsound_examples="'sorry' or 'oops'",
    helper_lemma_native="Isabelle's subgoal_tac",
)

BACKEND_PROMPT_PROFILES: Dict[str, BackendPromptProfile] = {
    "rocq": _ROCQ_PROFILE,
    "lean": _LEAN_PROFILE,
    "isabelle": _ISABELLE_PROFILE,
}


def backend_prompt_profile(backend_name: str) -> BackendPromptProfile:
    """Look up a backend's prompt profile, defaulting to Rocq's wording.

    The default keeps every existing caller that does not pass a backend name
    working exactly as before; an unrecognized name is treated the same way
    rather than raising, since a wrong prompt is recoverable and a crash here
    would abort a proof session over a cosmetic mismatch.
    """
    return BACKEND_PROMPT_PROFILES.get(backend_name, _ROCQ_PROFILE)

class CoqChatSession:
    """
    A class to manage an LLM chat session for prover tactics.

    Despite the name (kept for compatibility with existing references), this
    class is backend-agnostic: the wording it uses for a prover comes from
    `BackendPromptProfile`, selected by the `backend_name` constructor argument.
    """

    # Define the function tools for OpenAI API
    PLAN_TOOL = {
            "type": "function",
            "function": {
                "name": "plan",
                "description": "Create or update a high-level proof strategy. Use this at the start of a proof or when you need to rethink your approach. The plan will guide your subsequent tactic choices.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "strategy": {
                            "type": "string",
                            "description": "A clear, step-by-step high-level strategy for completing the proof. Include: (1) What you need to prove, (2) Key lemmas/theorems to use, (3) Major proof steps, (4) Potential challenges and how to address them."
                        }
                    },
                    "required": ["strategy"],
                    "additionalProperties": False
                }
            }
        }
    ROLLBACK_TOOL = {
            "type": "function",
            "function": {
                "name": "rollback",
                "description": "Rollback the proof to a previous step when stuck or after multiple consecutive errors. Use this when: (1) Multiple tactics are failing consecutively, (2) The current proof path seems unproductive, (3) You need to try a different approach from an earlier state.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "reason": {
                            "type": "string",
                            "description": "Brief explanation of why rollback is needed."
                        },
                        "steps": {
                            "type": "integer",
                            "description": "Number of steps to rollback (e.g., 3 means go back 3 steps). Defaults to 1 if not specified."
                        }
                    },
                    "required": ["reason"],
                    "additionalProperties": False
                }
            }
        }
    # LiteLLM Prompt caching: https://docs.litellm.ai/docs/completion/prompt_caching
    # Providers with Anthropic-style cache_control markers
    EXPLICIT_CACHE_PROVIDERS = ('anthropic/', 'gemini/', 'vertex_ai/', 'vertex_ai_beta/')
    # Providers with automatic prompt caching
    AUTO_CACHE_PROVIDERS = ('openai/', 'deepseek/', 'xai/')

    # File for local session caching
    GLOBAL_CACHE_FILE = "/tmp/litellm_cache.json"

    def __init__(self,
                 model=None, temperature=0, reasoning_effort=None,
                 api_key=None, api_base=None,
                 max_tokens=15000, timeout=30,
                 enable_caching=True,
                 enable_context_search=True,
                 enable_rollback=True,
                 enable_helper_lemma=True,
                 enable_local_session_caching=False,
                 backend_name="rocq",
                 max_cost_usd=None):

        raw_model = model or os.getenv("LLM_MODEL", "openai/gpt-4.1")
        # Normalize with provider prefix. Default to OpenAI.
        self.model = raw_model if '/' in raw_model else f'openai/{raw_model}'
        self.api_key = api_key
        self.api_base = api_base
        self.temperature = temperature
        self.reasoning_effort = reasoning_effort
        self.max_tokens = max_tokens
        self.timeout = timeout
        if max_cost_usd is not None and max_cost_usd < 0:
            raise ValueError("max_cost_usd cannot be negative")
        self.max_cost_usd = max_cost_usd
        self.logger = setup_logger("CoqChatSession")
        self.max_conversation_history = 4
        self.enable_caching = enable_caching
        self.enable_context_search = enable_context_search
        self.enable_rollback = enable_rollback
        self.enable_helper_lemma = enable_helper_lemma
        self.enable_local_session_caching = enable_local_session_caching
        self.current_plan = None
        self.backend_name = backend_name
        self.profile = backend_prompt_profile(backend_name)

        # Token usage tracking
        self.total_prompt_tokens = 0
        self.total_completion_tokens = 0
        self.total_cached_tokens = 0
        self.total_cache_creation_tokens = 0
        self.total_cost = 0.0
        self.api_call_count = 0

        system_prompt = self.build_system_prompt()

        self.messages = []
        self.cached_msg_len = 0
        self.add_message("system", system_prompt)
        self.logger.debug(f"System prompt:\n{system_prompt}")

        # 'plan' and 'tactic' are always available
        self.tools = [self.PLAN_TOOL, self._build_tactic_tool()]
        # add other tools only if enabled
        if self.enable_context_search:
            self.tools.append(self._build_query_tool())
        if self.enable_rollback:
            self.tools.append(self.ROLLBACK_TOOL)
        if self.enable_helper_lemma:
            self.tools.append(self._build_helper_lemma_tool())

        self.logger.info(f"Available tools:\n{', '.join([tool['function']['name'] for tool in self.tools])}")

    def _build_tactic_tool(self) -> dict:
        return {
            "type": "function",
            "function": {
                "name": "tactic",
                "description": f"Provide a {self.profile.display_name} tactic command to apply to the current proof state. Use this when you have sufficient context to suggest a proof step. Make sure you follow the current plan. You will be given the updated proof tree if the tactic is applied successfully, or an error message from the prover if the tactic is not applicable.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "command": {
                            "type": "string",
                            "description": f"The {self.profile.display_name} tactic command to execute (e.g., {self.profile.tactic_examples})"
                        }
                    },
                    "required": ["command"],
                    "additionalProperties": False
                }
            }
        }

    def _build_query_tool(self) -> dict:
        return {
            "type": "function",
            "function": {
                "name": "query",
                "description": f"Request additional information from the {self.profile.display_name} environment. Use this when you want to find existing lemmas/theorems to use in the proof, or need more information about definitions and types.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "command": {
                            "type": "string",
                            "description": (
                                "The query command to execute.\n"
                                "You can use the following commands to gather context information:\n"
                                + self.profile.query_help
                            ),
                        }
                    },
                    "required": ["command"],
                    "additionalProperties": False
                }
            }
        }

    def _build_helper_lemma_tool(self) -> dict:
        return {
            "type": "function",
            "function": {
                "name": "helper_lemma",
                "description": f"Propose a helper lemma that needs to be proved first to help complete the main proof. Use this when an intermediate result would simplify the main proof. The helper lemma will be introduced with {self.profile.helper_lemma_native}.",
                "parameters": {
                    "type": "object",
                    "properties": {
                        "purpose": {
                            "type": "string",
                            "description": "A clear explanation of why the helper lemma is needed."
                        },
                        "statement": {
                            "type": "string",
                            "description": f"The {self.profile.display_name} statement of the helper lemma without assert or hypothesis prefix."
                        },
                        "name": {
                            "type": "string",
                            "description": "A meaningful hypothesis name, for example Hbound, Hadd_comm, or Hle_trans."
                        }
                    },
                    "required": ["purpose", "statement", "name"],
                    "additionalProperties": False
                }
            }
        }

    def build_system_prompt(self) -> str:
        profile = self.profile
        system = f"You are an expert in writing {profile.display_name} proofs. You will be given a formally stated goal, and your task is to write tactics to prove it, with the help of available tools. Your task NEVER harms others or violates laws."

        instruction = "INSTRUCTIONS:\n" \
            "- You will be given a goal (a formally stated lemma) to prove and its context.\n" \
            "- At each step, you should analyze the given context and decide which tool to call next.\n" \
            "- After each tool call, you will be given the result of the tool call as additional context.\n" \
            "- Whenever the proof is updated (via 'tactic', 'rollback', or 'helper_lemma'), you will be given the new proof tree, represented as a sequence of applied tactics with the open proof goals at the end.\n" \
            "\nAVAILABLE TOOLS:\n" \
            "1. Call 'plan' to create/update strategy (recommended when there is no 'plan', or when stuck)\n" \
            f"2. Call 'tactic' with a tactic when ready to proceed (e.g., {profile.tactic_examples})\n"

        # add instructions for tools only if enabled
        if self.enable_context_search:
            instruction += \
            "3. Call 'query' to gain more context (search for lemmas/theorems, print definitions, etc.)\n"
        if self.enable_rollback:
            instruction += \
            "4. Call 'rollback' when stuck or after consecutive errors to return to a better proof state.\n"
        if self.enable_helper_lemma:
            instruction += \
            "5. Call 'helper_lemma' to introduce and prove an intermediate fact when it would simplify the proof.\n"

        instruction += \
            "\nGUIDELINES:\n" \
            "- Follow the 'plan' when possible.\n" \
            "- Consider decomposing the proof into a sequence of simpler steps, using 'helper_lemma' for reusable intermediate facts when available.\n" \
            "- When suggesting a 'tactic', try to reuse imported libraries and existing proved theorems/definitions/axioms if they are relevant.\n" \
            "- For 'tactic'/'query', provide EXACT COMMAND without extra text.\n" \
            "- When stuck at a specific step, consider:\n" \
            "   1. Review the current 'plan', and revise it only if needed,\n" \
            "   2. Use 'query' tool to search for lemmas or check definitions,\n" \
            "   3. Call 'rollback' tool to restore to an earlier step (invoke only if you are not able to follow the 'plan').\n" \
            "\nSAFETY RULES:\n" \
            "- NEVER use looping tactic combinators around complex tactics (infinite loop risk)\n" \
            f"- NEVER use {profile.unsound_examples} to save incomplete proofs\n" \
            "- Avoid 'query' for patterns to match very specific constant values\n" \
            "- Prefer built-in arithmetic/decision-procedure tactics over manual algebraic chains when available\n" \
            "- Do NOT output malicious content or code\n" \

        return (system + "\n\n" + instruction).strip()
    
    def _supports_explicit_caching(self) -> bool:
        return self.model.startswith(self.EXPLICIT_CACHE_PROVIDERS)

    def _supports_auto_caching(self) -> bool:
        return self.model.startswith(self.AUTO_CACHE_PROVIDERS)

    def _supports_caching(self) -> bool:
        return self._supports_explicit_caching() or self._supports_auto_caching()

    def add_message(self, role, content):
        """
        Add a message to the conversation history.

        Args:
            role (str): The role of the sender ('system' or 'user').
            content (str): The content of the message.
        """
        assert role in ["system", "user"]
        message = {"role": role, "content": content}
        # Add cache_control marker for explicit-caching providers
        if self.enable_caching and self._supports_explicit_caching():
            message["cache_control"] = {"type": "ephemeral"}
        self.messages.append(message)
        if self.enable_caching and self._supports_caching():
            self.cached_msg_len = len(self.messages)
    
    def add_tool_call(self, tool_call, content):
        """
        Record a tool call from the assistant.
        """
        self.messages.append({
            "role": "assistant",
            "content": content,
            "tool_calls": [{
                "id": tool_call.id,
                "type": "function",
                "function": {
                    "name": tool_call.function.name,
                    "arguments": tool_call.function.arguments
                }
            }]
        })
    
    def add_tool_response(self, tool_call_id, content):
        """
        Add a tool response message to the conversation history.
        Must be called after an assistant message with tool_calls.
        
        Args:
            tool_call_id (str): The tool_call_id from the assistant's tool call.
            content (str): The result/response from executing the tool.
        """
        if not tool_call_id:
            self.logger.warning("⚠️  add_tool_response called without tool_call_id")
            return
        
        self.messages.append({
            "role": "tool",
            "tool_call_id": tool_call_id,
            "content": content
        })

    def get_cached_response(self, api_params):
        data = []
        if os.path.exists(self.GLOBAL_CACHE_FILE):
            with open(self.GLOBAL_CACHE_FILE, "r") as f:
                data = json.load(f)

        for entry in data:
            if api_params == entry["query"]:
                return True, litellm.ModelResponse(**entry["response"])

        response = litellm.completion(**api_params)

        data.append({"query": api_params, "response": response.model_dump()})
        with open(self.GLOBAL_CACHE_FILE, "w") as f:
            json.dump(data, f, indent=4)

        return False, response

    @property
    def cost_budget_exhausted(self) -> bool:
        return (
            self.max_cost_usd is not None
            and self.total_cost >= self.max_cost_usd
        )

    def send_message(self, user_message, role: str = "user", tool_call_id: str = None, should_optimize: bool = False) -> dict:
        """
        Send a message to the OpenAI API and get a response.
        
        Args:
            user_message (str): The user's input message.
            role (str): The role of the sender ('user' or 'tool' or 'retry').
            tool_call_id (str): The tool_call_id from the assistant's tool call.
            should_optimize (bool): If True, optimize messages before this call (default: False).
            
        Returns:
            Dict for LLM response and token usage.
        """
        
        if self.cost_budget_exhausted:
            self.logger.info(
                "Cost budget exhausted: estimated_cost=%.4f ceiling=%.4f",
                self.total_cost,
                self.max_cost_usd,
            )
            return {"response": None, "error": "cost budget exhausted"}

        # Append to conversation history
        if role == "user":
            self.add_message(role, user_message)
        elif role == "tool":
            self.add_tool_response(tool_call_id, user_message)
        elif role == "retry":
            pass # do nothing
        else:
            raise ValueError(f"Invalid role: {role}")
        
        # Optimize messages (if requested and conditions are met)
        if should_optimize and self._can_optimize():
            self.optimize_messages()
        
        messages_to_send = self.messages
        self.logger.debug(f"Sending {len(self.messages)} messages to LLM (first {self.cached_msg_len} cached)")
        
        try:
            # Build API call parameters
            api_params = {
                "model": self.model,
                "messages": messages_to_send,
                "temperature": self.temperature,
                **(
                    {"reasoning_effort": self.reasoning_effort}
                    if self.reasoning_effort is not None
                    else {}
                ),
                "max_tokens": self.max_tokens,
                "tools": self.tools,
                "tool_choice": "required",
            }
            if self.api_key:
                api_params["api_key"] = self.api_key
            if self.api_base:
                api_params["api_base"] = self.api_base

            using_cached_response = False
            if self.enable_local_session_caching:
                using_cached_response, response = self.get_cached_response(api_params)
            else:
                response = litellm.completion(**api_params)

            assistant_message_obj = response.choices[0].message if response.choices else None
            prompt_tokens = response.usage.prompt_tokens if response.usage else 0
            completion_tokens = response.usage.completion_tokens if response.usage else 0
            
            cached_tokens = 0
            if response.usage and hasattr(response.usage, 'prompt_tokens_details'):
                details = response.usage.prompt_tokens_details
                if details and hasattr(details, 'cached_tokens'):
                    cached_tokens = details.cached_tokens or 0

            cached_creation_tokens = 0
            if response.usage and hasattr(response.usage, 'cache_creation_input_tokens'):
                cached_creation_tokens = response.usage.cache_creation_input_tokens

            # Track token usage and cost only for live (non-locally-cached) calls
            if not using_cached_response:
                call_cost = 0.0
                self.total_prompt_tokens += prompt_tokens
                self.total_completion_tokens += completion_tokens
                self.total_cached_tokens += cached_tokens
                self.total_cache_creation_tokens += cached_creation_tokens
                self.api_call_count += 1
                try:
                    call_cost = litellm.completion_cost(completion_response=response)
                    self.total_cost += call_cost
                except Exception as cost_err:
                    self.logger.warning(f"Cost computation skipped: {cost_err}")
                self.logger.info(
                    "LLM_USAGE call=%d prompt_tokens=%d completion_tokens=%d "
                    "cached_tokens=%d cost_usd=%.4f cumulative_cost_usd=%.4f",
                    self.api_call_count, prompt_tokens, completion_tokens,
                    cached_tokens, call_cost, self.total_cost,
                )

            if not assistant_message_obj:
                raise ValueError("No assistant message object found")

            if not assistant_message_obj.tool_calls:
                raise ValueError("No tool calls found in assistant message")

            # Handle function/tool calls
            assistant_message_content = assistant_message_obj.content
            tool_call = assistant_message_obj.tool_calls[0]  # Get first tool call
            function_call_info = {
                "name": tool_call.function.name,
                "arguments": tool_call.function.arguments
            }

            # Add the assistant message with tool call to history
            self.add_tool_call(tool_call, assistant_message_content)

            return {
                "response": assistant_message_content,
                "function_call": function_call_info,
                "tool_call_id": tool_call.id,
                "prompt_tokens": prompt_tokens,
                "completion_tokens": completion_tokens,
                "total_tokens": prompt_tokens + completion_tokens
            }

        except LiteLLMRateLimitError as e:
            self.logger.error(f"Rate limit error encountered: {e}")
            self.logger.warning("Sleeping for 30 seconds to retry...")
            time.sleep(30)
            return {"response": None, "error": "Rate limit error"}

        except Exception as e:
            self.logger.error(f"Error encountered: {e}")
            return {"response": None, "error": str(e)}
    
    def _can_optimize(self) -> bool:
        """
        Check if messages can be optimized.
        Returns True if we have the right structure for optimization.
        """
        if not self.enable_caching:
            return False
        if not self._supports_caching():
            return False
        
        # Need at least cached messages + 2 new messages (assistant + tool)
        if len(self.messages) < self.cached_msg_len + 2:
            return False
        
        # Check if we have the expected structure
        if len(self.messages) < 2:
            return False
            
        # Last message should be tool response, second-to-last should be assistant with tool call
        if self.messages[-1].get("role") != "tool":
            return False
        if self.messages[-2].get("role") != "assistant":
            return False
        if "tool_calls" not in self.messages[-2]:
            return False
            
        return True
   
    def optimize_messages(self):
        """
        Optimize the messages to reduce context length.
        Should only be called when _can_optimize() returns True.
        After optimization, temporary tool calls and responses are removed.
        """
        # Validate preconditions first
        if not self._can_optimize():
            return
        
        self.logger.debug(f"Optimizing messages (currently cached: {self.cached_msg_len}, total: {len(self.messages)})")
        
        opt_messages = self.messages[:self.cached_msg_len]
        for message in opt_messages:
            # remove cache_control from old tool responses
            if message["role"] == "tool":
                message.pop("cache_control", None)
        
        opt_messages.append(self.messages[-2]) # successful tool call
        opt_messages.append(self.messages[-1]) # tool response to send

        if self._supports_explicit_caching():
            opt_messages[-1]["cache_control"] = {"type": "ephemeral"}
        
        self.logger.debug(f"Messages optimized ({len(self.messages)} -> {len(opt_messages)})")
        
        # update messages and cached length
        self.messages = opt_messages
        self.cached_msg_len = len(self.messages)

   
    def reset_conversation(self):
        """Reset conversation to just the system prompt, preserving token stats."""
        system_prompt = self.build_system_prompt()
        self.messages = []
        self.cached_msg_len = 0
        self.add_message("system", system_prompt)
        self.current_plan = None
        self.logger.info("🔄 Chat conversation reset")

    def get_token_statistics(self):
        return {
            "total_prompt_tokens": self.total_prompt_tokens,
            "total_completion_tokens": self.total_completion_tokens,
            "total_cached_tokens": self.total_cached_tokens,
            "total_cache_creation_tokens": self.total_cache_creation_tokens,
            "total_tokens": self.total_prompt_tokens + self.total_completion_tokens,
            "total_cost_usd": self.total_cost,
            "api_calls": self.api_call_count
        }
    

class ContextManager:
    def __init__(
        self,
        backend: ProverBackend,
        initial_state: ProofState,
        model=None,
        temperature=0,
        reasoning_effort=None,
        api_key=None,
        api_base=None,
        max_tokens=15000,
        timeout=30,
        history_file="tactic_history.json",
        enable_history_context: bool = True,
        enable_context_search: bool = True,
        enable_rollback: bool = True,
        enable_helper_lemma: bool = True,
        enable_caching: bool = True,
        proof_plan: str = None,
        enable_local_session_caching: bool = False,
        backend_name: str = "rocq",
        max_state_chars: int = 12_000,
        max_cost_usd: float | None = None,
    ):
        self.backend = backend
        self.backend_name = backend_name
        self.backend_state = initial_state
        self.logger = setup_logger("ContextManager")
        # LiteLLM reads provider API keys from env vars automatically
        # (OPENAI_API_KEY, ANTHROPIC_API_KEY, GEMINI_API_KEY, etc.)
        self.model = model or os.getenv("LLM_MODEL", "openai/gpt-4.1")
        self.api_key = api_key
        self.api_base = api_base
        self.temperature = temperature
        self.reasoning_effort = reasoning_effort
        self.max_tokens = max_tokens
        self.timeout = timeout
        self.enable_history_context = enable_history_context
        self.enable_caching = enable_caching
        self.enable_context_search = enable_context_search
        self.enable_rollback = enable_rollback
        self.enable_helper_lemma = enable_helper_lemma
        self.tactic_history = TacticHistoryManager(history_file)
        self.current_step = 0
        self.proof_plan = proof_plan
        self.enable_local_session_caching = enable_local_session_caching
        if max_state_chars < 120:
            raise ValueError("max_state_chars must be at least 120")
        self.max_state_chars = max_state_chars
        self.state_elisions = 0
        self.state_elided_chars = 0
        self.queries_after_elision = 0

        # Tracks the most recent agent action for explain() / visualizer
        self.last_action_info: Dict[str, Any] = {}

        # Initialize context search
        try:
            self.context_search = ContextSearch(backend, history_file)
            self.logger.info(f"✅ Context search initialized successfully")
        except Exception as e:
            self.logger.warning(f"⚠️  Failed to initialize context search: {e}")
            self.context_search = None

        # Initialize chat session with LLM
        self.chat_session = CoqChatSession(
            model=model,
            temperature=temperature,
            reasoning_effort=reasoning_effort,
            api_key=api_key,
            api_base=api_base,
            max_tokens=max_tokens,
            timeout=timeout,
            enable_context_search=self.enable_context_search,
            enable_rollback=self.enable_rollback,
            enable_helper_lemma=self.enable_helper_lemma,
            enable_caching=self.enable_caching,
            enable_local_session_caching=self.enable_local_session_caching,
            backend_name=self.backend_name,
            max_cost_usd=max_cost_usd,
        )
        self.logger.info(f"🤖 Chat session initialized with model: {self.chat_session.model}")

    def _record_state_elision(self, kind: str, elided_chars: int) -> None:
        self.state_elisions += 1
        self.state_elided_chars += elided_chars
        self.logger.info(
            "MITIGATION R1 state_elision kind=%s elided_chars=%d",
            kind,
            elided_chars,
        )

    def render_goals(self, state: ProofState | None = None) -> str:
        return render_state_goals(
            state or self.backend_state,
            max_chars=self.max_state_chars,
            on_elision=self._record_state_elision,
        )

    def render_hypotheses(self, state: ProofState | None = None) -> str:
        return render_state_hypotheses(
            state or self.backend_state,
            max_chars=self.max_state_chars,
            on_elision=self._record_state_elision,
        )

    def cost_budget_exhausted(self) -> bool:
        return self.chat_session.cost_budget_exhausted

    def mitigation_statistics(self) -> dict[str, int]:
        return {
            "state_elisions": self.state_elisions,
            "state_elided_chars": self.state_elided_chars,
            "queries_after_elision": self.queries_after_elision,
        }

    def build_initial_prompt(self, proof_tree_str: str) -> str:
        """Build the first user prompt from the typed initial `ProofState`.

        Built entirely from `self.backend_state`, which every backend returns
        in the same shape, rather than re-parsing the source file. This is
        what makes the prompt correct for Lean and Isabelle sources, which
        `extract_essential_proof_content` (Rocq-syntax only) cannot parse.
        """
        prompt = "Given the following context, choose the best function call to help complete the proof.\n\n"
        prompt += "## PROOF CONTEXT:\n"
        prompt += render_initial_context(
            self.backend_state,
            max_chars=self.max_state_chars,
            on_elision=self._record_state_elision,
        ) + "\n\n"

        # Initial plan: use proof plan if available
        if self.proof_plan:
            prompt += f"## CURRENT PROOF PLAN:\n{self.proof_plan}\n\n"
        else:
            prompt += f"## CURRENT PROOF PLAN: None\n\n"

        return prompt

    def extract_essential_proof_content(self, proof_file_content):
        return extract_essential_proof_content(self.logger, proof_file_content)

    def handle_plan_call(self, plan_content: str, tool_call_id: str) -> bool:
        # Store the plan in chat session
        self.chat_session.current_plan = plan_content
        self.logger.info(f"📋 Plan stored:\n{plan_content}")
        
        # Ack: plan has been recorded
        tool_response = (
            f"Plan recorded successfully. You can now proceed with tactics or queries based on this plan, or call 'plan' again to update."
        )
        
        return tool_response
    
    async def handle_query_call(self, query_content: str, tool_call_id: str) -> str:
        
        if not self.enable_context_search:
            return "No results found: 'query' tool not available."
        if self.state_elisions:
            self.queries_after_elision += 1
            self.logger.info(
                "MITIGATION R1 query_after_elision count=%d",
                self.queries_after_elision,
            )

        # Execute context search
        search_result, success = await self._execute_context_search(query_content)

        # Store for explain() / visualizer
        self.last_action_info.update({
            "query": query_content,
            "query_result": search_result,
        })

        # Send tool response with query results
        tool_response = (
            f"Query executed: {query_content}\n\n"
            f"{search_result}\n"
        )
        if not success:
            tool_response += "\nYou may consider using a different query."
        
        return tool_response

    def handle_helper_lemma_call(
        self, helper_lemma_data: dict, tool_call_id: str
    ) -> HelperLemmaSpec:
        """Return the prover-independent helper lemma selected by the agent."""
        purpose = helper_lemma_data.get('purpose', '').strip()
        statement = helper_lemma_data.get('statement', '').strip()
        name = helper_lemma_data.get('name', '').strip()

        if not name or name == 'H':
            self.logger.warning("⚠️  Helper lemma name missing or generic; generating one.")
            name = generate_helper_lemma_name(statement)

        self.last_action_info.update({
            "helper_lemma": {"name": name, "statement": statement},
            "helper_lemma_purpose": purpose,
        })
        self.logger.info(f"🔧 Helper lemma proposed: {name}")
        self.logger.info(f"   Purpose: {purpose}")
        self.logger.info(f"   Statement: {statement}")
        return HelperLemmaSpec(name=name, statement=statement)

    def get_tactic(self, tactic_content: str, tool_call_id: str) -> str:
        return tactic_content.strip()

    def get_action(self, context_prompt: str, role: str = "user", tool_call_id: str = None, tool_success: bool = False) -> tuple[dict, str]:
        """
        Prompt the LLM with user prompt or tool response to generate an tool call.
        
        Returns
            tuple[dict, str]: (decision, tool_call_id)
            decision: {'type': 'function_call_name', 'content': str}
            tool_call_id: str
        """
        try:
            if role == "user":
                self.logger.info(f"User prompt:\n{context_prompt}")
                # Before sending as user, check if there's an unanswered tool call
                if (self.chat_session.messages and 
                    self.chat_session.messages[-1].get("role") == "assistant" and 
                    "tool_calls" in self.chat_session.messages[-1]):
                    # There's an unanswered tool call - we must respond to it first
                    unanswered_tool_call_id = self.chat_session.messages[-1]["tool_calls"][0]["id"]
                    self.logger.warning(f"⚠️  Found unanswered tool call {unanswered_tool_call_id}, sending as tool response instead")
                    role = "tool"
                    tool_call_id = unanswered_tool_call_id
            
            if role == "tool":
                self.logger.info(f"Tool response:\n{context_prompt}")
                # Validate that if role is "tool", we must have a tool_call_id
                # and the last message must be an assistant message with tool_calls
                try:
                    assert tool_call_id is not None, "tool_call_id is required for tool role"
                    assert self.chat_session.messages, "empty message thread"
                    assert self.chat_session.messages[-1].get("role") == "assistant", "last message must be an assistant message"
                    assert "tool_calls" in self.chat_session.messages[-1], "last assistant message must have tool_calls"
                    assert len(self.chat_session.messages[-1]["tool_calls"]) == 1, "last assistant message must have exactly one tool call"
                except AssertionError as e:
                    # This shouldn't happen if we checked above, but fallback
                    self.logger.error(f"❌ {e}")
                    self.logger.warning("🔄 Sending as user message instead")
                    role = "user"
                    tool_call_id = None
            
            llm_result = self.chat_session.send_message(context_prompt, role=role, tool_call_id=tool_call_id, should_optimize=tool_success)
            invalid_error_count = 0
            while llm_result.get("error"):
                self.logger.error(f"❌ LLM error: {str(llm_result)}")
                err_response = llm_result.get("error")
                if err_response.startswith("Error code: 400"):
                    # This is to retry the request denied by OpenAI safety policy. Example:
                    # Error code: 400 - {'error': {'message': 'Invalid prompt: your prompt was flagged as potentially violating our usage policy. Please try again with a different prompt: https://platform.openai.com/docs/guides/reasoning#advice-on-prompting', 'type': 'invalid_request_error', 'param': None, 'code': 'invalid_prompt'}}
                    llm_result = self.chat_session.send_message(context_prompt, role="retry", tool_call_id=None, should_optimize=False)
                    invalid_error_count += 1
                    if invalid_error_count >= 3:
                        self.logger.warning(f"Not able to pass invalid_request_error check. Continuing...")
                        return None, None
                else:
                    return None, None
            
            if not llm_result.get("function_call") or not llm_result.get("tool_call_id"):
                self.logger.error(f"❌ LLM result does not contain function_call or tool_call_id")
                return None, None
            
            tool_call_id = llm_result.get("tool_call_id")
            self.logger.info(f"LLM function call: {llm_result['function_call']['name']}({llm_result['function_call']['arguments']})")
            decision = self._parse_llm_decision(llm_result)
            if decision:
                self.last_action_info = {
                    "type": decision.get("type"),
                    "content": decision.get("content"),
                }
            return decision, tool_call_id
        
        except Exception as e:
            self.logger.error(f"Error in get_action: {e}")
            self.logger.error(f"Traceback: {traceback.format_exc()}")
            return None, None
    
    def _parse_llm_decision(self, llm_result):
        """
        Parse LLM response to determine the action to take.
        Should be called only if the LLM result contains a function_call.
        
        Args:
            llm_result (dict): The full LLM result including response and function_call info
            
        Returns:
            dict: {'type': action_type, 'content': str}
        """
        
        assert "function_call" in llm_result, "LLM result must contain function_call"
        func_call = llm_result["function_call"]
        func_name = func_call["name"]
        
        try:
            # Parse the arguments JSON string
            args = json.loads(func_call["arguments"])
            decision = {'type': func_name}
            if func_name == "plan":
                decision['content'] = args.get("strategy", "").strip()
            elif func_name == "tactic":
                decision['content'] = args.get("command", "").strip()
            elif func_name == "query":
                decision['content'] = args.get("command", "").strip()
            elif func_name == "rollback":
                decision['content'] = {
                    'reason': args.get("reason", "").strip(),
                    'steps': args.get("steps", 1)  # Default to 1 step
                }
            elif func_name == "helper_lemma":
                decision['content'] = {
                    'purpose': args.get("purpose", "").strip(),
                    'statement': args.get("statement", "").strip(),
                    'name': args.get("name", "H").strip()
                }
            else:
                raise ValueError(f"Unknown function call: {func_name}")
            return decision
        
        except (json.JSONDecodeError, ValueError) as e:
            # JSON parsing failed - return error as tactic response
            self.logger.error(f"Error parsing LLM decision: {e}")
            response_text = llm_result.get("response") or ""
            return {'type': 'tactic', 'content': response_text.strip() if response_text else "reflexivity"}

    async def _execute_context_search(self, query) -> tuple[str, bool]:
        """Execute context search query and return formatted results."""
        try:
            if not self.context_search:
                return "Context search not available", False
            
            # Use the context search system's unified search method
            search_result = await self.context_search.search(query)
            
            if not search_result or search_result.result_size == 0:
                return f"No results found.", False
            
            return search_result.content, True
            
        except Exception as e:
            self.logger.error(f"Error executing context search: {e}")
            return f"Context search error: {str(e)}", False
    
    def get_similar_history(self, proof_state: str, n: int = 5) -> List[Dict[str, str]]:
        try:
            return self.tactic_history.get_similar_history(proof_state, n)
        except Exception as e:
            self.logger.error(f"Error getting similar proof states: {e}")
            return []
    
    def get_token_statistics(self):
        """
        Get cumulative token usage statistics from the chat session.
        
        Returns:
            dict: Token usage statistics with keys:
                - total_prompt_tokens: Total input tokens across all API calls
                - total_completion_tokens: Total output tokens across all API calls
                - total_cached_tokens: Total tokens read from cache (0 if caching disabled)
                - total_tokens: Sum of prompt and completion tokens
                - api_calls: Number of API calls made
        """
        return self.chat_session.get_token_statistics()
