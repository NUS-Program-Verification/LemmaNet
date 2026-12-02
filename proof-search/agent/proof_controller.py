import copy
import os
import re

from pathlib import Path
from typing import Dict, Optional, Any, List
from backend.coq_interface import CoqInterface
from agent.context_manager import ContextManager
from agent.proof_tree import ProofTree
from agent import visualizer
from utils.recorder import create_proof_recorder
from utils.logger import clean_ansi_codes, setup_logger
from utils.coq_utils import hints_from_error, goal_diff, parse_assert_statement, extract_theorem_name
from utils.config import InteractiveConfig

class ProofController:
    """
    Main controller for the proof agent. Orchestrates the proof search process
    by coordinating between tactic generation, execution, and state management.
    """
    
    def __init__(
        self,
        coq_interface: CoqInterface,
        context_manager: ContextManager,
        max_steps: int = 50,
        max_errors: int = 3,
        enable_recording: bool = True,
        enable_error_feedback: bool = True,
        enable_hammer: bool = False,
        max_context_search: int = 3,
        history_file: str = "tactic_history.json",
        recording_output_dir: str = "data/statistics",
        output_dir: Optional[str] = None,
        interactive: Optional[InteractiveConfig] = None
    ):
        
        self.steps_since_restart = 0
        self.max_steps_before_restart = 200

        # Setup logger
        self.logger = setup_logger("ProofController")

        self.max_context_search = max_context_search
        self.enable_error_feedback = enable_error_feedback
        self.enable_hammer = enable_hammer
        
        self.coq = coq_interface
        self.context_manager = context_manager
        self.coq_chat_session = context_manager.chat_session

        # The run's output directory: where the proof tree is saved, beside the
        # log and the resulting .v. None when the caller has no run directory,
        # in which case the tree falls back to the proof file's own directory.
        self.output_dir = output_dir
        
        self.is_successful = False
        self.give_up = False

        self.proof_tree = None

        # Interactive mode
        self.interactive = interactive or InteractiveConfig()

        self.max_steps = max_steps
        self.max_errors = max_errors

        # Initialize counters and history
        self.global_step_id = 0         # Global ID for tool call / proof step
        self.gen_step_count = 0         # Counts generated tactics and rollbacks toward max_steps
        self.successful_tactics = []    # Global successful tactics
        self.failed_tactics = []        # Global failed tactics
        self.query_commands = []        # Global query commands

        # Interactive session state
        self._pending_hints: List[str] = []        # User hints to inject into next prompt
        self._tactics_with_states: List[Dict] = [] # All applied tactics (user + agent); source field distinguishes them

        # Helper lemma state
        self.helper_lemma_stack = []
        self.MAX_HELPER_LEMMA_DEPTH = 3

        # Initialize proof recorder
        self.enable_recording = enable_recording
        if self.enable_recording:
            try:
                self.recorder = create_proof_recorder(
                    output_dir=recording_output_dir,
                    auto_save=True
                )
            except Exception as e:
                self.logger.error(f"❌ Failed to initialize proof recorder: {e}")
                self.recorder = None
                self.enable_recording = False
        else:
            self.recorder = None
            self.logger.info(f"📊 Proof recording disabled")

        
        # Initialize tactic history manager with proper error handling and path consistency
        try:
            # Normalize the history file path to ensure consistency
            if not os.path.isabs(history_file):
                # Convert relative path to absolute path in the data directory
                current_dir = Path(__file__).parent.parent  # Go up to proof-search directory
                history_path = str(current_dir / "data" / history_file)
            else:
                history_path = history_file
            
            self.logger.info(f"📁 Normalized history path: {history_path}")
            
            # ALWAYS try to get it from context_manager first to avoid multiple instances
            if context_manager.tactic_history:
                existing_path = str(context_manager.tactic_history.history_file)
                self.logger.info(f"📁 ContextManager has existing history: {existing_path}")
                
                # Check if paths match (normalize both for comparison)
                if os.path.normpath(existing_path) == os.path.normpath(history_path):
                    self.tactic_history = context_manager.tactic_history
                    self.logger.info(f"✅ Using existing TacticHistoryManager from ContextManager (paths match)")
                else:
                    self.logger.warning(f"⚠️ Path mismatch - existing: {existing_path}, requested: {history_path}")
                    # Use existing one but log the discrepancy
                    self.tactic_history = context_manager.tactic_history
                    self.logger.warning(f"⚠️ Using existing TacticHistoryManager despite path mismatch")
                    
            else:
                # Create new instance only if context_manager doesn't have one
                from agent.history_recorder import TacticHistoryManager
                
                # Ensure the directory exists
                os.makedirs(os.path.dirname(history_path), exist_ok=True)
                
                self.tactic_history = TacticHistoryManager(history_path)
                self.logger.info(f"✅ Created new TacticHistoryManager: {history_path}")
                
                # Share it back to context_manager to avoid duplication
                if not context_manager.tactic_history:
                    context_manager.tactic_history = self.tactic_history
                    self.logger.info(f"📤 Shared TacticHistoryManager back to ContextManager")
                
            # Test the history manager
            stats = self.tactic_history.get_statistics()
            actual_path = str(self.tactic_history.history_file)
            self.logger.info(f"📊 Tactic history initialized: {stats.get('total_entries', 0)} existing entries")
            self.logger.info(f"📁 Final history file path: {actual_path}")
            
            # Verify file exists or can be created
            if Path(actual_path).exists():
                file_size = Path(actual_path).stat().st_size
                self.logger.info(f"📄 History file exists: {file_size} bytes")
            else:
                self.logger.info(f"📄 History file will be created on first save: {actual_path}")
            
        except Exception as e:
            import traceback
            self.logger.error(f"❌ Failed to initialize TacticHistoryManager: {e}")
            self.logger.error(f"📋 Full error trace: {traceback.format_exc()}")
            self.tactic_history = None         
    
    #####################
    ## Cleanup methods ##
    #####################
    
    def _check_for_cleanup(self):
        """Periodic memory cleanup and server restart."""
        if self.steps_since_restart > self.max_steps_before_restart:
            self.logger.info(f"🔄 Preventive maintenance after {self.steps_since_restart} steps")
            
            # Clean up large states first
            self._cleanup_large_states()
            
            if self.coq.restart_coq_server():
                self.steps_since_restart = 0
                # Reload current state
                self._reload_current_proof_state()
            else:
                self.logger.error("❌ Failed to restart Coq server")
    
    def _cleanup_large_states(self):
        """Clean up large proof states that might cause memory issues."""
        try:
            # Clear chat history if it gets too long
            if self.coq_chat_session:
                if hasattr(self.coq_chat_session, 'messages'):
                    messages = self.coq_chat_session.messages
                    if len(messages) > 20:  # Keep only last 20 messages
                        self.coq_chat_session.messages = messages[-20:]
                        self.logger.info("🧹 Cleaned up chat session history")
                
            # Clear query command history
            if len(self.query_commands) > 10:
                self.query_commands = self.query_commands[-10:]
                self.logger.info("🧹 Cleaned up query command history")
                
        except Exception as e:
            self.logger.warning(f"⚠️ Error during cleanup: {e}")
        
    def _reload_current_proof_state(self):
        """Reload the current proof state after server restart."""
        try:
            # Store current file path if not already stored
            file_path = self.coq.proof_file.path
            self.logger.info(f"🔄 Reloading proof file: {file_path}")
            
            success = self.coq.load()
            if success:
                self.logger.info("✅ Proof file reloaded successfully")
                
                return True
            else:
                self.logger.error("❌ Failed to reload proof file")
                return False
        
        except Exception as e:
            self.logger.error(f"❌ Error during proof state reload: {e}")
            return False

    #####################
    ##  Proof methods  ##
    #####################

    def _detect_theorem_name(self) -> str:
        """
        Name of the theorem about to be proved, read from its statement. Used when
        the caller supplies none, so history keeps provenance instead of 'unnamed'.
        """
        proof = self.coq.get_unproven_proof()
        if not proof:
            return ""
        name = extract_theorem_name(proof.text)
        if name:
            self.logger.info(f"📛 Detected theorem name: {name}")
        else:
            self.logger.warning(f"⚠️  Could not read a theorem name from: {proof.text[:60]}")
        return name

    def _init_proof_session(self, theorem_name: str = None) -> bool:
        """
        Initialize all state for a new proof attempt.
        Called by both prove_theorem() and InteractiveSessionManager.
        Returns False if initialization fails (e.g., no unproven proof found).
        """
        self.current_theorem_name = theorem_name or self._detect_theorem_name() or 'unnamed'
        self.logger.info(f"🚀 Starting proof for: {self.current_theorem_name}")
        self.logger.info(f"⚙️  Max steps: {self.max_steps}")

        # Start recording
        if self.enable_recording and self.recorder:
            try:
                proof_file = self.coq.proof_file
                if proof_file is None:
                    raise ValueError("No proof file available")
                self.recorder.start_proof_recording(
                    proof_file=proof_file,
                    theorem_name=self.current_theorem_name,
                    metadata={'max_steps': self.max_steps, 'controller_version': '1.0'},
                    proof_file_path=self.coq.source_path
                )
            except Exception as e:
                self.logger.error(f"❌ Failed to start proof recording: {e}")

        # Reset counters
        self.is_successful = False
        self.give_up = False
        self.global_step_id = 0
        self.gen_step_count = 0
        self.successful_tactics = []
        self.failed_tactics = []
        self.query_commands = []
        self._pending_hints = []
        self._tactics_with_states = []
        self.helper_lemma_stack = []

        # Check for unproven proof
        unproven_proof = self.coq.get_unproven_proof()
        if not unproven_proof:
            self.logger.error("❌ No unproven proof available")
            return False

        self._init_proof_tree()
        self.logger.info("🌳 Initialized new ProofTree")

        if self.enable_recording and self.recorder:
            self.recorder.start_proving_time()

        return True

    def _finish_proof(self, tactics_with_states: List[Dict[str, Any]]):
        """
        Finalize a proof attempt: record history, save tree, end recording.
        Called by prove_theorem() and InteractiveSessionManager.
        """
        tree_dir = Path(self.output_dir) if self.output_dir else Path(self.coq.file_path).parent
        tree_dir.mkdir(parents=True, exist_ok=True)
        prefix = self.current_theorem_name + "_"

        completion_message = (
            "Proof completed" if self.is_successful
            else "Max steps reached" if self.gen_step_count >= self.max_steps
            else "Proof aborted" if self.give_up
            else "Unable to proceed"
        )

        if self.is_successful:
            self.logger.info(f"🔍 Recording successful proof with {len(tactics_with_states)} tactics")
            self._record_successful_proof(tactics_with_states)

        self.proof_tree.save_to_png(str(tree_dir / "proof_tree_final"), prefix=prefix)
        self.proof_tree.save_to_json(str(tree_dir / "proof_tree_final.json"), prefix=prefix)

        if self.enable_recording and self.recorder:
            try:
                self.recorder.end_proof_recording(
                    success=self.is_successful,
                    message=completion_message,
                    final_stats={
                        'successful_tactics': len(self.successful_tactics),
                        'failed_tactics': len(self.failed_tactics),
                        'query_commands': len(self.query_commands),
                        'steps_taken': self.global_step_id,
                        'steps_to_completion': self.gen_step_count if self.is_successful else None,
                        'successful_tactics_list': self.successful_tactics,
                        'query_commands_list': self.query_commands,
                    }
                )
            except Exception as e:
                self.logger.error(f"❌ Failed to end proof recording: {e}")


    def prove_theorem(self, theorem_name: str = None) -> bool:
        """Main entry point for autonomous proof generation."""
        if not self._init_proof_session(theorem_name):
            return False

        tactics_with_states = self.main_loop()

        self._finish_proof(tactics_with_states)
        return self.is_successful


    def main_loop(self) -> List[Dict[str, Any]]:
        """
        Main agent loop for autonomous (non-interactive) mode.
        Drives step_generator() to completion and returns the accumulated tactics.
        """
        for _ in self.step_generator():
            pass
        return self._tactics_with_states


    def step_generator(self):
        """
        Generator version of the agent loop. Yields a result dict after each
        tactic attempt or rollback. Plans and queries are executed transparently.

        Yield format:
          {'type': 'tactic', 'tactic': str, 'success': bool, 'error': str|None,
           'goals_after': str, 'proof_complete': bool}
          {'type': 'rollback', 'success': bool, 'distance': int}
          {'type': 'done', 'success': bool}

        Requires _init_proof_session() to have been called first.
        self._tactics_with_states is updated in-place so callers always see current state.
        """
        # self._tactics_with_states holds all applied tactics (user + agent, in order).
        # source field on each entry distinguishes them. Using an instance variable
        # means external user rollback is visible when the generator resumes.

        consecutive_queries = 0
        consecutive_errors = 0
        error_tactics = []
        abort_pending = False  # set by a first 'Abort.'; a second one confirms giving up

        def _clear_error_tracking():
            nonlocal consecutive_queries, consecutive_errors, error_tactics, abort_pending
            consecutive_queries = 0
            consecutive_errors = 0
            error_tactics.clear()
            abort_pending = False

        tool_call_id = None
        should_optimize = False
        role = "user"
        proof_tree_str = self.proof_tree.get_proof_tree_string()
        prompt = self.context_manager.build_initial_prompt(proof_tree_str)

        while self.gen_step_count < self.max_steps:
            if self.global_step_id > self.max_steps * (self.max_context_search + 1):
                self.gen_step_count = self.max_steps  # so that proof completion message is "Max steps reached"
                self.logger.info(f"\n{'='*60}\n📊 [PROOF STEP {self.global_step_id}] {self.gen_step_count}/{self.max_steps}. Exiting...")
                break

            # Inject pending user hints
            if self._pending_hints:
                hints_text = "\n".join(f"- {h}" for h in self._pending_hints)
                prompt += f"\n\n## USER GUIDANCE:\n{hints_text}\n"
                self._pending_hints.clear()

            self.steps_since_restart += 1
            self.global_step_id += 1
            self.logger.info(f"\n{'='*60}\n📊 [PROOF STEP {self.global_step_id}] {self.gen_step_count}/{self.max_steps}\n{'='*60}")

            proof_state = self._build_proof_state()

            current_step_count = len(self._tactics_with_states)
            current_step_count_coq = len(self.coq.proof.steps) if self.coq.proof.steps else 0
            expected_coq_steps = current_step_count + 1  # +1 for Proof.
            self.logger.debug(f"Step count: total={current_step_count}, coq_file={current_step_count_coq}")
            if expected_coq_steps != current_step_count_coq:
                self.logger.error(f"Error: Step count mismatch! expected={expected_coq_steps} != coq={current_step_count_coq}. Exiting early...")
                exit(1)

            decision, tool_call_id = self.context_manager.get_action(prompt, role=role, tool_call_id=tool_call_id, should_optimize=should_optimize)

            if decision is None:
                self.logger.error(f"❌ Step {self.global_step_id}: Failed to parse LLM decision. Skipping step.")
                prompt = "Failed to parse your response. Please ensure you're calling one of the available functions."
                tool_call_id = None
                role = "user"
                consecutive_errors += 1
                if consecutive_errors > self.max_errors:
                    self.logger.error(f"❌ Step {self.global_step_id}: LLM call failed. Exiting...")
                    self.logger.debug(f"Last few messages: {self.context_manager.chat_session.messages[-5:]}")
                    break
                continue

            decision_type = decision.get('type')
            decision_content = decision.get('content')
            role = "tool"
            should_optimize = False

            if decision_type == 'plan':
                should_optimize = True
                prompt = self.context_manager.handle_plan_call(decision_content, tool_call_id)
                print(visualizer.render_action('plan', decision_content))
                self.logger.info(f"✅ Step {self.global_step_id}: PLAN FUNCTION CALLED!")
                continue  # plan is transparent

            elif decision_type == 'query':
                consecutive_queries += 1
                if consecutive_queries > self.max_context_search:
                    prompt = "You have hit the maximum number of 'query' calls. Please proceed with the current information until a successful 'tactic', 'helper_lemma', or 'rollback' is applied."
                    self.logger.info(f"⚠️  Step {self.global_step_id}: QUERY MAX REACHED ({self.max_context_search})")
                    continue
                if consecutive_queries > 1 and decision_content == self.query_commands[-1]:
                    prompt = "You have just queried this information. Please provide a different query."
                    self.logger.info(f"⚠️  Step {self.global_step_id}: REPEATED QUERY -- skipped!")
                    continue
                prompt = self._run_query(decision_content, tool_call_id)
                print(visualizer.render_action('query', decision_content))
                if consecutive_queries == self.max_context_search:
                    prompt += "\n\nYou have hit the maximum number of 'query' calls. Please proceed with the current information until a successful 'tactic', 'helper_lemma', or 'rollback' is applied."
                self.logger.info(f"✅ Step {self.global_step_id}: QUERY success: {decision_content}")
                continue  # query is transparent

            elif decision_type == 'rollback':
                rollback_data = decision_content
                rollback_reason = rollback_data.get('reason', 'No reason provided')
                rollback_steps = rollback_data.get('steps', 1)
                self.gen_step_count += 1
                self.logger.info(f"🔄 Step {self.global_step_id}: ROLLBACK {rollback_steps} step{'s' if rollback_steps != 1 else ''}: {rollback_reason}")

                agent_only = [t for t in self._tactics_with_states if t.get('source') != 'user']
                rollback_result = self._execute_rollback(
                    agent_only, rollback_reason, proof_tree_str, rb_steps=rollback_steps
                )

                if rollback_result['success']:
                    target_index = rollback_result['target_index']
                    target_step_number = rollback_result['target_step_number']
                    rollback_distance = rollback_result['rollback_distance']
                    # Keep tactics at or before the target step number
                    if target_index > 0:
                        self._tactics_with_states[:] = [t for t in self._tactics_with_states
                                                        if t['step_number'] <= target_step_number]
                    else:
                        self._tactics_with_states[:] = []
                    self._refresh_helper_lemma_stack_from_history()
                    should_optimize = True
                    _clear_error_tracking()
                    proof_tree_str = self.proof_tree.get_proof_tree_string()
                    self.logger.info(f"✅ Rollback successful: {rollback_distance} step{'s' if rollback_distance != 1 else ''} back to index {target_index} (step_number {target_step_number})")
                    print(visualizer.render_action('rollback', rollback_data))
                    prompt = (
                        f"Rollback completed successfully. Returned {rollback_distance} step{'s' if rollback_distance != 1 else ''} back to step {target_step_number}.\n\n"
                        f"## CURRENT PROOF TREE:\n{proof_tree_str}\n\n"
                        "Now consider a different approach to complete the proof. Update the plan if needed. Avoid repeating the same tactics that led to this rollback."
                    )
                    yield {'type': 'rollback', 'success': True, 'distance': rollback_distance}
                else:
                    prompt = f"Rollback failed: {rollback_result.get('message', 'Unknown error')}\nPlease continue with tactics."
                    self.logger.error(f"❌ Rollback failed: {rollback_result.get('message')}")
                    print(visualizer.render_action(
                        'rollback', {**rollback_data, 'message': rollback_result['message']}, False
                    ), end='')
                    yield {'type': 'rollback', 'success': False, 'distance': 0}
                continue

            elif decision_type == 'helper_lemma':

                self.gen_step_count += 1 # Update generation step count

                # Handle helper lemma proposal - returns the formatted assert statement
                tactic_content = self.context_manager.handle_helper_lemma_call(decision_content, tool_call_id)

                hl_result = self.open_helper_lemma(
                    tactic_content, source='agent', purpose=decision_content['purpose']
                )

                if hl_result['depth_exceeded']:
                    prompt = f"Helper lemma proposal rejected: maximum nesting depth ({self.MAX_HELPER_LEMMA_DEPTH}) reached.\n"
                    prompt += f"Current depth: {len(self.helper_lemma_stack)}. Please use regular tactics instead of proposing new helper lemmas.\n"
                    prompt += "Consider using existing hypotheses or searching for relevant lemmas."
                    yield {'type': 'tactic', 'tactic': 'helper_lemma', 'success': False,
                           'error': 'Maximum helper lemma depth reached', 'goals_after': proof_state.get('goals', ''), 'proof_complete': False}
                    continue

                if hl_result['success']:
                    _clear_error_tracking()
                    should_optimize = True
                    proof_tree_str = self.proof_tree.get_proof_tree_string()

                    if hl_result['replayed']:
                        prompt = f"Helper lemma proved automatically from cached proof. Returned to parent proof context.\n\n"
                        prompt += "## CURRENT PROOF TREE:\n"
                        prompt += f"{proof_tree_str}\n"
                        prompt += f"Hypotheses: {hl_result['hypotheses_after'] if hl_result['hypotheses_after'] else 'None'}\n"
                    else:
                        # No cached proof or replay failed --> prove manually
                        prompt = f"Helper lemma assert statement applied successfully. You are now in a sub-proof context.\n\n"
                        prompt += "## CURRENT PROOF TREE:\n"
                        prompt += f"{proof_tree_str}\n\n"
                        prompt += f"Hypotheses: {hl_result['hypotheses_after'] if hl_result['hypotheses_after'] else 'None'}\n\n"
                        prompt += "Please provide tactics to prove this helper lemma."

                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': True,
                           'error': None, 'goals_after': hl_result['goals_after'], 'proof_complete': False}
                else:
                    # Failed to apply helper lemma assert statement
                    failed_error = hl_result['error']
                    consecutive_errors += 1

                    prompt = f"Helper lemma assert statement application failed with error: {failed_error}\n"
                    prompt += "Please revise the helper lemma statement or try a different approach.\n"
                    if self.enable_error_feedback:
                        prompt += hints_from_error(tactic_content, failed_error)

                    # Add history feedback
                    prompt += self._provide_history_feedback(consecutive_errors)

                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': False,
                           'error': failed_error, 'goals_after': proof_state.get('goals', '').strip(), 'proof_complete': False}

                continue

            elif decision_type == 'tactic':
                self.gen_step_count += 1
                tactic_content = self.context_manager.get_tactic(decision_content, tool_call_id)

                if tactic_content.startswith(("Search", "Print", "Check", "About")):
                    prompt = f"You have supplied a 'query' as a 'tactic'. Please call the 'query' tool instead.\n"
                    query_response = self._run_query(decision_content, tool_call_id)
                    prompt += query_response
                    self.logger.info(f"⚠️  Step {self.global_step_id}: QUERY AS TACTIC!")
                    self.gen_step_count -= 1
                    consecutive_queries += 1
                    consecutive_errors += 1
                    continue

                # Early abort: first 'Abort.' asks for confirmation, second one gives up
                if tactic_content in ["Abort.", "abort.", ]:
                    if not abort_pending:
                        abort_pending = True
                        self.gen_step_count -= 1
                        prompt = (
                            "You have requested to abort the proof. If the goal is truly unprovable or you see no way "
                            "forward, reply with the 'tactic' 'Abort.' once more to give up permanently. "
                            "Otherwise, suggest a *different* tactic, review your plan, query for relevant terms, "
                            "or roll back to an earlier state.\n"
                        )
                        self.logger.warning(f"⚠️  Step {self.global_step_id}: ABORT REQUESTED -- confirmation needed!")
                        continue
                    self.logger.warning(f"⚠️  Step {self.global_step_id}: ABORT CONFIRMED -- giving up!")
                    self.give_up = True
                    break

                if tactic_content in ["Admitted.", "admit."]:
                    prompt = "Tactic not allowed. Suggest a *different* tactic.\n"
                    prompt += "If some errors persist, you may consider (1) reviewing your plan, (2) searching/querying for relevant terms, or (3) rolling back to an earlier state."
                    self.logger.info(f"⚠️  Step {self.global_step_id}: ADMITTED TACTIC -- skipped!")
                    consecutive_errors += 1
                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': False,
                           'error': 'Admitted not allowed', 'goals_after': '', 'proof_complete': False}
                    continue

                if tactic_content in error_tactics:
                    prompt = "This tactic has been tried and failed. Suggest a *different* tactic.\n"
                    prompt += "If some errors persist, you may consider (1) reviewing your plan, (2) searching/querying for relevant terms, or (3) rolling back to an earlier state."
                    self.logger.info(f"⚠️  Step {self.global_step_id}: REPEATING FAILED TACTIC -- skipped!")
                    consecutive_errors += 1
                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': False,
                           'error': 'Repeated failed tactic', 'goals_after': '', 'proof_complete': False}
                    continue

                subgoals_before = self.coq.get_subgoals()
                goals_before = proof_state.get('goals', '').strip()
                hypotheses_before = proof_state.get('hypotheses', '').strip()

                prompt = ""
                success = self._apply_tactic(tactic_content)

                print(visualizer.render_action('tactic', tactic_content, success))

                if not success:
                    consecutive_errors += 1
                    error_tactics.append(tactic_content)
                    self.failed_tactics.append(tactic_content)
                    failed_error = self.coq.get_last_error()
                    self.logger.info(f"⚠️  Step {self.global_step_id}: TACTIC APPLICATION failed")

                    if consecutive_errors == self.max_errors + 1 and self.enable_hammer:
                        success = self._try_hammer()

                    if not success:
                        prompt += f"Tactic application failed with error: {failed_error}\n"
                        prompt += hints_from_error(tactic_content, failed_error)
                        if consecutive_errors > self.max_errors:
                            prompt += "\nIf errors persist, you may consider using other available tools."
                        prompt += self._provide_history_feedback(consecutive_errors)
                        yield {'type': 'tactic', 'tactic': tactic_content, 'success': False,
                               'error': failed_error, 'goals_after': goals_before, 'proof_complete': False}
                        continue
                    else:
                        prompt += "Application failed with supplied tactic, but hammer succeeded.\n"

                # Tactic succeeded
                should_optimize = True
                _clear_error_tracking()
                self.logger.info(f"🏆 Tactic applied: '{tactic_content}'")

                current_goals_after = self.coq.get_goal_str()
                current_hypotheses_after = self.coq.get_hypothesis()
                subgoals_after = self.coq.get_subgoals()

                tactic_with_state = self._handle_successful_tactic(
                    tactic_content, subgoals_before, subgoals_after,
                    goals_before, current_goals_after, hypotheses_before, current_hypotheses_after
                )
                if not tactic_with_state:
                    consecutive_errors += 1
                    error_tactics.append(tactic_content)
                    self.failed_tactics.append(tactic_content)
                    failed_error = self.coq.get_last_error()
                    prompt = f"Tactic application rejected: {failed_error}\n"
                    yield {
                        'type': 'tactic',
                        'tactic': tactic_content,
                        'success': False,
                        'error': failed_error,
                        'goals_after': goals_before,
                        'proof_complete': False,
                    }
                    continue
                tactic_with_state['source'] = 'agent'
                self._tactics_with_states.append(tactic_with_state)

                post_tactic_status = self.coq.get_proof_completion_status()
                if post_tactic_status['ready_for_qed'] and not post_tactic_status['qed_already_applied']:
                    # Rocq may still reject Qed after goals disappear.
                    if self.coq.apply_qed():
                        post_tactic_status = self.coq.get_proof_completion_status()
                proof_complete = post_tactic_status['is_complete'] and post_tactic_status['qed_already_applied']

                self.logger.info(f"✅ Step {self.global_step_id}: TACTIC APPLIED SUCCESSFULLY!")

                if proof_complete:
                    self.is_successful = True
                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': True,
                           'error': None, 'goals_after': '', 'proof_complete': True}
                    break

                closed_lemma = self.close_helper_lemma_if_complete(
                    subgoals_after, current_goals_after, current_hypotheses_after, source='agent'
                )
                if closed_lemma is not None:
                    print(visualizer.render_action('helper_lemma_closed', closed_lemma, True), end='')
                    proof_tree_str = self.proof_tree.get_proof_tree_string()
                    prompt += (
                        "Helper lemma sub-proof completed and closed with '}'. Returned to parent proof context.\n\n"
                        f"## CURRENT PROOF TREE:\n{proof_tree_str}\n"
                        f"Hypotheses: {closed_lemma['hypotheses_after'] if closed_lemma['hypotheses_after'] else 'None'}\n"
                    )
                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': True,
                           'error': None, 'goals_after': closed_lemma['goals_after'], 'proof_complete': False}
                else:
                    proof_tree_str = self.proof_tree.get_proof_tree_string()
                    goals_after_str = str(current_goals_after).strip() if current_goals_after else ''
                    goals_before_str = goals_before

                    prompt += f"Tactic '{tactic_content}' applied successfully.\n\n"
                    if goals_after_str != goals_before_str:
                        prompt += f"## CURRENT PROOF TREE:\n{proof_tree_str}\n"
                    else:
                        prompt += "Goals: No changes.\n"
                    prompt += f"Hypotheses: {current_hypotheses_after if current_hypotheses_after else 'None'}\n"

                    yield {'type': 'tactic', 'tactic': tactic_content, 'success': True,
                           'error': None, 'goals_after': goals_after_str, 'proof_complete': False}

            else:
                prompt = f"Invalid function call: {decision_type}"
                self.logger.error(f"❌ Step {self.global_step_id}: INVALID FUNCTION CALL!")
                continue

        yield {'type': 'done', 'success': self.is_successful}

    def _run_query(self, query_content: str, tool_call_id: str) -> str:
        """Run a query and log whether it succeeded."""
        self.query_commands.append(query_content)
        response, success = self.context_manager.handle_query_call(query_content, tool_call_id)
        if success:
            self.logger.info(f"✅ Step {self.global_step_id}: QUERY completed: {query_content}")
        else:
            self.logger.warning(f"❌ Step {self.global_step_id}: QUERY failed: {query_content}")
        return response

    ############################
    ##  Proof tree / state   ##
    ############################

    def _init_proof_tree(self):
        """Initialize a fresh proof tree with a root node from current Coq state."""
        self.proof_tree = ProofTree()
        initial_goals = self.coq.get_goal_str()
        self.logger.info(f"🎯 Initial goals: {initial_goals}")
        initial_hypotheses = self.coq.get_hypothesis()
        self.proof_tree.add_node(
            tactic="Proof.",
            goals_before=initial_goals.strip() if initial_goals else '',
            goals_after=initial_goals.strip() if initial_goals else '',
            hypotheses_before=initial_hypotheses.strip() if initial_hypotheses else '',
            hypotheses_after=initial_hypotheses.strip() if initial_hypotheses else '',
            step_number=0,
            subgoals_after=self.coq.get_subgoals()
        )

    #####################
    ##  Proof helpers  ##
    #####################

    def _record_successful_proof(self, tactics_with_states: List[Dict[str, Any]]):
        """
        Record a successful tactic application sequence in history.
        This function should only be called if the sequence is a complete proof.
        """
        # Record each tactic in the sequence
        for state in tactics_with_states:
            self.context_manager.tactic_history.add_successful_tactic(
                tactic=state['tactic'],
                goals_before=state['goals_before'],
                goals_after=state['goals_after'],
                hypotheses_before=state['hypotheses_before'],
                hypotheses_after=state['hypotheses_after'],
                theorem_name=self.current_theorem_name,
                step_number=state['step_number'],
                source=state.get('source', 'agent')
            )

    def _replay_helper_lemma_proof(
        self,
        cached_tactics: List[str],
        successful_tactics_with_states: List[Dict[str, Any]],
        source: str = 'agent',
    ) -> bool:
        """Replay a cached proof for a helper lemma sub-proof.
        Applies all inner tactics, the closing brace, and pops the stack.
        Returns True if the full sub-proof completed successfully."""

        # Cached tactics do not include assert or open brace
        # Cached tactics shoud end with closing brace
        assert cached_tactics[-1] == '}'

        for tactic in cached_tactics:
            subgoals_before = self.coq.get_subgoals()
            goals_before = (self.coq.get_goal_str() or '').strip()
            hyps_before = (self.coq.get_hypothesis() or '').strip()

            if not self._apply_tactic(tactic):
                self.logger.error(f"❌ Cached tactic failed during replay: {tactic}")
                return False

            self.global_step_id += 1
            subgoals_after = self.coq.get_subgoals()
            goals_after = self.coq.get_goal_str()
            hyps_after = self.coq.get_hypothesis()

            tw = self._handle_successful_tactic(
                tactic, subgoals_before, subgoals_after,
                goals_before, goals_after,
                hyps_before, hyps_after
            )
            if not tw:
                # The tactic was already undone in Rocq; the stack is untouched
                # because '}' is popped only after the loop.
                self.logger.error(f"❌ Cached tactic rejected by proof tree during replay: {tactic}")
                return False
            tw['source'] = source
            successful_tactics_with_states.append(tw)
            self.successful_tactics.append(tactic)

        # '}' was the last cached tactic
        self.helper_lemma_stack.pop()
        self.logger.info(f"🔁 Helper lemma auto-replayed from cache ({len(cached_tactics)} tactics)")
        return True

    def _record_successful_helper_lemma(
        self,
        assert_state: Dict[str, Any],
        proof_tactics_with_states: List[Dict[str, Any]],
    ):
        """Record a complete helper lemma (assert + proof) for exact replay."""
        try:
            self.context_manager.tactic_history.add_successful_helper_lemma(
                assert_statement=assert_state['tactic'],
                proof_tactics=[t['tactic'] for t in proof_tactics_with_states],
                theorem_name=self.current_theorem_name,
            )
            self.logger.info(f"📝 Recorded helper lemma: {assert_state['tactic'][:60]}")
        except Exception as e:
            self.logger.error(f"❌ Failed to record helper lemma: {e}")

    ###############################
    ##  Helper lemma lifecycle   ##
    ###############################
    # Both step_generator() and the REPL drive helper lemmas through these.

    def helper_lemma_enabled(self) -> bool:
        """Whether helper lemmas are available at all (ablation.enable_helper_lemma)."""
        return self.context_manager.enable_helper_lemma

    def helper_lemma_context(self) -> List[Dict[str, Any]]:
        """Open helper lemma sub-proofs, outermost first; brace_index locates each '{'."""
        stack: List[Dict[str, Any]] = []
        states = self._tactics_with_states
        for idx, state in enumerate(states):
            tactic = state['tactic'].strip()
            if tactic == '{':
                assert_statement = states[idx - 1]['tactic'].strip() if idx > 0 else ''
                name, statement = parse_assert_statement(assert_statement)
                stack.append({
                    'assert_statement': assert_statement,
                    'name': name,
                    'statement': statement,
                    'brace_index': idx,
                })
            elif tactic == '}' and stack:
                stack.pop()
        return stack

    def open_helper_lemma(self, assert_statement: str, source: str = 'agent', purpose: str = '') -> Dict[str, Any]:
        """
        Introduce a helper lemma: apply its assert, then '{' to enter the sub-proof.
        A cached proof of the same statement is replayed (result['replayed']).

        The caller allocates the assert's step number, as it does for any tactic.
        Returns: success, error, depth_exceeded, replayed, depth, assert_statement,
        name, statement, purpose, goals_after, hypotheses_after.
        """
        name, statement = parse_assert_statement(assert_statement)
        result: Dict[str, Any] = {
            'success': False,
            'error': None,
            'depth_exceeded': False,
            'replayed': False,
            'depth': len(self.helper_lemma_stack),
            'assert_statement': assert_statement,
            'name': name,
            'statement': statement,
            'purpose': purpose,
            'goals_after': '',
            'hypotheses_after': '',
        }

        if len(self.helper_lemma_stack) >= self.MAX_HELPER_LEMMA_DEPTH:
            result['depth_exceeded'] = True
            result['error'] = f"Maximum helper lemma nesting depth ({self.MAX_HELPER_LEMMA_DEPTH}) reached"
            self.logger.warning(f"⚠️  Helper lemma depth limit reached ({self.MAX_HELPER_LEMMA_DEPTH}). Rejecting new helper lemma proposal.")
            print(visualizer.render_action('helper_lemma', result, False), end='')
            return result

        self.logger.info(f"🔧 Step {self.global_step_id}: HELPER LEMMA proposed (current depth: {len(self.helper_lemma_stack)})")
        self.logger.info(f"Generated tactic:\n{assert_statement}")

        if self.enable_recording and self.recorder:
            self.recorder.record_helper_lemma(assert_statement)

        subgoals_before = self.coq.get_subgoals()
        goals_before = (self.coq.get_goal_str() or '').strip()
        hypotheses_before = (self.coq.get_hypothesis() or '').strip()

        success = self._apply_tactic(assert_statement)
        tactic_with_state = None
        if success:
            # Assert succeeded: record it, then open the sub-proof with '{'
            subgoals_after_assert = self.coq.get_subgoals()
            hypotheses_after_assert = self.coq.get_hypothesis()
            goals_after_assert = self.coq.get_goal_str()

            tactic_with_state = self._handle_successful_tactic(
                assert_statement,
                subgoals_before, subgoals_after_assert,
                goals_before, goals_after_assert,
                hypotheses_before, hypotheses_after_assert
            )
            # False means the proof tree rejected it and the assert was undone in Rocq
            success = bool(tactic_with_state)
        if not success:
            result['error'] = self.coq.get_last_error()
        print(visualizer.render_action('helper_lemma', result, success), end='')

        if not success:
            self.failed_tactics.append(assert_statement)
            self.logger.info(f"⚠️  Step {self.global_step_id}: HELPER LEMMA TACTIC failed with error: {result['error']}")
            return result

        tactic_with_state['source'] = source
        self._tactics_with_states.append(tactic_with_state)

        brace_success = self._apply_tactic("{")
        if brace_success:
            self.helper_lemma_stack.append('{')
            self.logger.info(f"🔧 Pushed '{{' to helper lemma stack (depth: {len(self.helper_lemma_stack)})")

        assert brace_success, "Failed to apply opening brace after helper lemma"

        subgoals_after_brace = self.coq.get_subgoals()
        hypotheses_after_brace = self.coq.get_hypothesis()
        goals_after_brace = self.coq.get_goal_str()

        # INCREMENT STEP COUNT before applying opening brace
        # This ensures { gets its own unique step number
        self.global_step_id += 1
        self.logger.debug(f"📊 Incremented step count to {self.global_step_id} before applying opening brace")

        tactic_with_state = self._handle_successful_tactic(
            "{",
            subgoals_after_assert, subgoals_after_brace,
            goals_after_assert, goals_after_brace,
            hypotheses_after_assert, hypotheses_after_brace
        )
        if not tactic_with_state:
            # '{' was undone in Rocq; drop it from the stack. The assert stays
            # applied, so its goal is left open in the unbraced proof.
            self.helper_lemma_stack.pop()
            result['error'] = self.coq.get_last_error()
            self.failed_tactics.append("{")
            self.logger.error(f"❌ Opening brace rejected by proof tree: {result['error']}")
            return result
        tactic_with_state['source'] = source
        self._tactics_with_states.append(tactic_with_state)

        result['success'] = True
        result['depth'] = len(self.helper_lemma_stack)
        result['goals_after'] = goals_after_brace or ''
        result['hypotheses_after'] = hypotheses_after_brace or ''
        self.logger.info(f"✅ Step {self.global_step_id}: HELPER LEMMA ASSERT AND OPENING BRACE APPLIED SUCCESSFULLY!")

        # Try to auto-replay a cached proof for this helper lemma
        cached_proof = self.tactic_history.find_helper_lemma_proof(assert_statement) if self.tactic_history else None
        if cached_proof:
            result['replayed'] = self._replay_helper_lemma_proof(
                cached_proof, self._tactics_with_states, source=source
            )
            if result['replayed']:
                # inner tactics, closing brace and stack pop are all handled
                result['depth'] = len(self.helper_lemma_stack)
                result['goals_after'] = self.coq.get_goal_str() or ''
                result['hypotheses_after'] = self.coq.get_hypothesis() or ''
                self.logger.info(f"✅ Step {self.global_step_id}: HELPER LEMMA APPLIED AND AUTO-PROVED!")

        return result

    def close_helper_lemma_if_complete(
        self,
        subgoals_before: Any,
        goals_before: str,
        hypotheses_before: str,
        source: str = 'agent',
        record: bool = True,
    ) -> Optional[Dict[str, Any]]:
        """
        Close the innermost helper lemma sub-proof when its goal is discharged.
        The *_before arguments describe the state after the last tactic and before
        the '}' that close_helper_lemma() appends.

        Returns None while the sub-proof is still open. record=False keeps the
        proof out of history, as when 'admit' discharged it.
        """
        if not self.helper_lemma_stack:
            return None
        if not self.coq.is_helper_lemma_ready_to_close() or not self.coq.close_helper_lemma():
            return None

        proof = self.coq._current_proof()
        assert proof and proof.steps and proof.steps[-1].text.strip() in ['}', ' }']

        self.logger.info(f"🎉 Helper lemma sub-proof completed! Closing brace applied")
        self.logger.debug(f"📚 Helper lemma stack depth before closing: {len(self.helper_lemma_stack)}")

        self.helper_lemma_stack.pop()
        self.logger.info(f"✅ Returned to parent proof context")
        self.logger.debug(f"📚 Helper lemma stack depth after closing: {len(self.helper_lemma_stack)}")

        subgoals_after_brace = self.coq.get_subgoals()
        goals_after_brace = self.coq.get_goal_str()
        hypotheses_after_brace = self.coq.get_hypothesis()

        # INCREMENT STEP COUNT after applying closing brace
        # This ensures } gets its own unique step number
        self.global_step_id += 1
        self.logger.debug(f"📊 Incremented step count to {self.global_step_id} after applying closing brace")

        tactic_with_state = self._handle_successful_tactic(
            "}",
            subgoals_before, subgoals_after_brace,
            goals_before, goals_after_brace,
            hypotheses_before, hypotheses_after_brace
        )
        if not tactic_with_state:
            # '}' was undone in Rocq, so the sub-proof is open again
            self.helper_lemma_stack.append('{')
            self.logger.error(f"❌ Closing brace rejected by proof tree: {self.coq.get_last_error()}")
            return None
        tactic_with_state['source'] = source
        self._tactics_with_states.append(tactic_with_state)

        # Walk back to this sub-proof's '{', stepping over nested pairs: stopping at
        # the first '{' would record a nested lemma against this proof's tail.
        brace_idx = None
        nested = 0
        for idx in range(len(self._tactics_with_states) - 2, -1, -1):  # skip the '}' just added
            tactic = self._tactics_with_states[idx]['tactic'].strip()
            if tactic == '}':
                nested += 1
            elif tactic == '{':
                if nested == 0:
                    brace_idx = idx
                    break
                nested -= 1

        # The proof is everything after '{'; the assert sits right before it
        hl_tactics_with_states = self._tactics_with_states[brace_idx + 1:] if brace_idx is not None else []
        assert_tactic_state = (
            self._tactics_with_states[brace_idx - 1]
            if brace_idx is not None and brace_idx > 0 else None
        )

        # Record the complete helper lemma as a reusable unit
        recorded = False
        if assert_tactic_state is not None and record:
            self._record_successful_helper_lemma(assert_tactic_state, hl_tactics_with_states)
            recorded = True

        assert_statement = assert_tactic_state['tactic'] if assert_tactic_state else ''
        return {
            'assert_statement': assert_statement,
            'name': parse_assert_statement(assert_statement)[0],
            'recorded': recorded,
            'goals_after': goals_after_brace or '',
            'hypotheses_after': hypotheses_after_brace or '',
        }

    def abandon_helper_lemma(self) -> Dict[str, Any]:
        """
        Roll back the innermost open helper lemma, removing its assert and '{'
        together with every tactic tried inside it.
        """
        open_lemmas = self.helper_lemma_context()
        if not open_lemmas:
            return {'success': False, 'message': 'Not inside a helper lemma sub-proof.'}

        # Remove the assert as well, so the parent goal is restored untouched
        assert_idx = max(0, open_lemmas[-1]['brace_index'] - 1)
        rb_steps = len(self._tactics_with_states) - assert_idx

        proof_tree_str = self.proof_tree.get_proof_tree_string() if self.proof_tree else ''
        result = self._execute_rollback(
            self._tactics_with_states,
            reason='Abandon helper lemma sub-proof',
            proof_tree_str=proof_tree_str,
            rb_steps=rb_steps,
        )

        if result['success']:
            target_step_number = result['target_step_number']
            if result['target_index'] > 0:
                self._tactics_with_states[:] = [
                    t for t in self._tactics_with_states if t['step_number'] <= target_step_number
                ]
            else:
                self._tactics_with_states[:] = []
            self._refresh_helper_lemma_stack_from_history()
            result['assert_statement'] = open_lemmas[-1]['assert_statement']
            result['name'] = open_lemmas[-1]['name']
            self.logger.info(f"🗑️  Abandoned helper lemma: {result['assert_statement'][:60]}")

        return result

    def _handle_successful_tactic(self, successful_tactic, subgoals_before, subgoals_after, goals_before, goals_after, hypotheses_before, hypotheses_after) -> Dict[str, Any]:
        """
        Handle successful tactic by updating proof tree. 
        Returns all the information about the tactic application as a dictionary.
        """
        tree_snapshot = copy.deepcopy((
            self.proof_tree.root,
            self.proof_tree.open_subgoals,
            self.proof_tree.active_node,
            self.proof_tree.live_goals,
        ))
        try:
            # Update proof tree
            tactic_with_state = self._update_proof_tree(subgoals_before, subgoals_after, successful_tactic, goals_before, goals_after, hypotheses_before, hypotheses_after)
            self.successful_tactics.append(successful_tactic)
            # Update in recorder
            if self.enable_recording and self.recorder:
                self.recorder.update_proof_statistics(
                    successful_tactics=len(self.successful_tactics),
                    failed_tactics=len(self.failed_tactics),
                    query_commands=len(self.query_commands),
                    total_steps=self.global_step_id
                )
            
            return tactic_with_state
            
        except Exception as e:
            self.logger.error(f"❌ Error handling successful tactic: {e}")
            (
                self.proof_tree.root,
                self.proof_tree.open_subgoals,
                self.proof_tree.active_node,
                self.proof_tree.live_goals,
            ) = tree_snapshot
            proof = getattr(self.coq, 'proof', None) if hasattr(self, 'coq') else None
            if proof is not None and proof.steps:
                self._restore_coq_step_count(len(proof.steps) - 1)
                self.coq.last_error = (
                    "Tactic was reverted because its goal transition could not "
                    f"be represented safely: {e}"
                )
            return False

    def _update_proof_tree(self, subgoals_before, subgoals_after, successful_tactic, goals_before, goals_after, hypotheses_before, hypotheses_after) -> Dict[str, Any]:
        """
        Maintain proof tree by adding nodes for branching / linear tactics.
        Returns the tactic_with_state dictionary.
        """
        try:
            if not self.proof_tree.open_subgoals:
                self.logger.warning(
                    f"⚠️  No open subgoals to attach tactic [{successful_tactic}] to. Skipping node addition."
                )
            elif (
                re.match(
                    r"^\s*(?:cycle\b|focus\s+\d+\b|unfocus\b)",
                    successful_tactic,
                    re.IGNORECASE,
                )
                or re.fullmatch(
                    r"\s*(?:\d+\s*:\s*)?[{}]\s*\.?\s*",
                    successful_tactic,
                )
            ):
                self.proof_tree.reorder_open_subgoals(subgoals_after)
            elif re.match(r"^\s*all\s*:", successful_tactic, re.IGNORECASE):
                if subgoals_after:
                    raise ValueError(
                        "all: is only proof-tree-safe when it closes every open goal"
                    )
                for target_index in reversed(range(len(self.proof_tree.open_subgoals))):
                    self.proof_tree.attach_to_correct_subgoal(
                        tactic=successful_tactic,
                        goals_before=goals_before,
                        goals_after="",
                        hypotheses_before=hypotheses_before,
                        hypotheses_after="",
                        step_number=self.global_step_id,
                        subgoals_before=subgoals_before,
                        subgoals_after=subgoals_after,
                        target_index=target_index,
                        replacement_subgoals=[],
                    )
            else:
                selector = re.match(r"^\s*(\d+)\s*:", successful_tactic)
                target_index = int(selector.group(1)) - 1 if selector else 0
                if not 0 <= target_index < len(subgoals_before):
                    raise ValueError(f"Invalid goal selector index {target_index + 1}")

                before_ids = self.proof_tree.goal_ids(subgoals_before)
                after_ids = self.proof_tree.goal_ids(subgoals_after)
                after_id_set = set(after_ids)
                if before_ids != [node.goal_id for node in self.proof_tree.open_subgoals]:
                    raise ValueError("Rocq and tree frontier IDs differ before the tactic")
                unselected_ids = set(before_ids) - {before_ids[target_index]}
                replacement_subgoals = [
                    goal for goal in subgoals_after if goal.goal_id not in unselected_ids
                ]
                if len(replacement_subgoals) > 1:
                    self.proof_tree.add_branching_node(
                        tactic=successful_tactic,
                        goals_before=goals_before,
                        goals_after=goals_after.strip() if goals_after else '',
                        hypotheses_before=hypotheses_before,
                        hypotheses_after=hypotheses_after.strip() if hypotheses_after else '',
                        step_number=self.global_step_id,
                        subgoals=replacement_subgoals,
                        target_index=target_index,
                    )
                else:
                    self.proof_tree.attach_to_correct_subgoal(
                        tactic=successful_tactic,
                        goals_before=goals_before,
                        goals_after=goals_after.strip() if goals_after else '',
                        hypotheses_before=hypotheses_before,
                        hypotheses_after=hypotheses_after.strip() if hypotheses_after else '',
                        step_number=self.global_step_id,
                        subgoals_before=subgoals_before,
                        subgoals_after=subgoals_after,
                        target_index=target_index,
                        replacement_subgoals=replacement_subgoals,
                    )
                # Shared evars can also solve goals outside the selected branch.
                for index in reversed(range(len(self.proof_tree.open_subgoals))):
                    node = self.proof_tree.open_subgoals[index]
                    if node.goal_id in unselected_ids and node.goal_id not in after_id_set:
                        self.proof_tree.attach_to_correct_subgoal(
                            successful_tactic, goals_before, "", hypotheses_before, "",
                            self.global_step_id, subgoals_before, subgoals_after,
                            target_index=index, replacement_subgoals=[],
                        )
            self.proof_tree.reorder_open_subgoals(subgoals_after)
        
        except Exception as tree_error:
            import traceback
            self.logger.error(f"❌ Error updating proof tree: {tree_error}")
            self.logger.error(f"📋 Tree update traceback: {traceback.format_exc()}")
            raise
        
        # --- End proof tree update ---
        return {
            'tactic': successful_tactic,
            'goals_before': goals_before.strip() if goals_before else '',
            'goals_after': goals_after.strip() if goals_after else '',
            'hypotheses_before': hypotheses_before.strip() if hypotheses_before else '',
            'hypotheses_after': hypotheses_after.strip() if hypotheses_after else '',
            'step_number': self.global_step_id
        }

    def _build_proof_state(self) -> Dict[str, Any]:
        """Build current proof state for tactic generation."""
        return {
            "goals": self.coq.get_goal_str(),
            "hypotheses": self.coq.get_hypothesis(),
            "step_number": self.global_step_id,
            "successful_tactics": self.successful_tactics[-5:],  # Last 5 successful tactics
            "failed_tactics": self.failed_tactics[-3:],  # Last 3 failed tactics
        }

    def _apply_tactic(self, tactic: str, allow_give_up: bool = False) -> bool:
        """Apply a single tactic to the current proof state.

        allow_give_up lets an explicit user 'admit' give up its goal. Given-up
        goals never come back, so the tree can treat the goal as closed.
        Shelved goals are still refused.
        """
        if re.match(r"^\s*abort\b", tactic, re.IGNORECASE):
            self.coq.last_error = "Abort is not a proof step and cannot enter the proof tree"
            return False
        if re.search(
            r"(?:^|[;.])\s*(?:shelve|shelve_unifiable|unshelve|give_up)\b",
            tactic,
            re.IGNORECASE,
        ):
            self.coq.last_error = (
                "Tactics that hide or restore shelved goals are not supported "
                "by proof-tree tracking"
            )
            return False

        all_selector = re.match(r"^\s*all\s*:", tactic, re.IGNORECASE)
        proof = getattr(self.coq, 'proof', None)
        step_count = len(proof.steps) if proof is not None else 0
        before_ids = set(self.proof_tree.goal_ids(self.coq.get_subgoals()))
        success = self.coq.apply_tactic(tactic)
        if not success:
            return False
        answer = self.coq._get_current_goals_cached()
        config = answer.goals if answer is not None else None
        hidden = []
        if config is not None:
            hidden = list(config.shelf) + ([] if allow_give_up else list(config.given_up))
        if before_ids.intersection(self.proof_tree.goal_ids(hidden)):
            self._restore_coq_step_count(step_count)
            self.coq.last_error = "Tactic was reverted because a tracked goal was shelved or given up"
            return False
        if not all_selector:
            return success

        if not self.coq.get_subgoals():
            return True

        self._restore_coq_step_count(step_count)
        self.coq.last_error = (
            "The 'all:' tactical was reverted because it did not close every "
            "open goal"
        )
        return False

    def _restore_coq_step_count(self, target_count: int) -> None:
        """Pop accepted steps until Rocq returns to ``target_count``."""
        proof = getattr(self.coq, 'proof', None) or self.coq.get_unproven_proof()
        if proof is None:
            raise RuntimeError("Cannot restore Rocq state without an active proof")

        while len(proof.steps) > target_count:
            self.coq.proof_file.pop_step(proof)
        if len(proof.steps) != target_count:
            raise RuntimeError(
                f"Could not restore Rocq to {target_count} proof steps"
            )
        self.coq.proof = proof
        self.coq._invalidate_goal_caches()
   
    def _execute_rollback(self, successful_tactics_with_states: List[Dict], reason: str, proof_tree_str: str, rb_steps: int) -> Dict[str, Any]:
        """
        Execute rollback using the number of steps to rollback.
        
        Args:
            successful_tactics_with_states: List of successful tactic records
            reason: Reason for rollback (from LLM)
            proof_tree_str: Current proof tree string
            rb_steps: Number of steps to rollback
            
        Returns:
            Dict with rollback result including success status and target step
        """
        try:
            if not successful_tactics_with_states:
                return {
                    'success': False,
                    'message': 'Cannot rollback - no successful tactics to rollback to'
                }
            
            self.logger.info(f"📊 Current state: {len(successful_tactics_with_states)} successful tactics")
            
            # Determine rollback target
            current_step_count = len(successful_tactics_with_states)
                        
            # Validate rollback steps
            if rb_steps <= 0:
                return {
                    'success': False,
                    'message': f'Invalid rollback steps: {rb_steps} (must be positive)'
                }
            
            # Calculate target index in successful_tactics_with_states
            target_index = max(0, current_step_count - rb_steps)
            rollback_distance = current_step_count - target_index

            # SPECIAL HANDLING: Check if the target tactic is '{' (opening brace)
            # If so, we need to rollback one more step to remove the preceding assert statement
            if target_index > 0 and target_index < len(successful_tactics_with_states):
                target_tactic = successful_tactics_with_states[target_index].get('tactic', '').strip()

                if target_tactic == '{':
                    self.logger.info(f"🔧 Detected rollback to opening brace '{{'. Rolling back one more step to remove helper lemma assert.")

                    # Check if there's a preceding tactic (should be the assert statement)
                    if target_index > 0:
                        preceding_tactic = successful_tactics_with_states[target_index - 1].get('tactic', '').strip()
                        self.logger.info(f"🔧 Preceding tactic: {preceding_tactic[:50]}...")

                        # Rollback one more step to include the assert statement
                        target_index -= 1
                        rollback_distance += 1

                        self.logger.info(f"🔧 Adjusted rollback: will remove both assert and opening brace (total {rollback_distance} steps)")

                        # Update helper lemma stack - pop one level since we're removing the opening brace
                        if self.helper_lemma_stack:
                            self.helper_lemma_stack.pop()
                            self.logger.info(f"🔧 Popped from helper lemma stack (new depth: {len(self.helper_lemma_stack)})")
                        
            # Get the actual step_number from the proof tree at this index
            # This is critical because successful_tactics_with_states may have gaps
            # (failed tactics are not included, so indices != step_numbers)
            if target_index > 0 and target_index <= len(successful_tactics_with_states):
                target_step_number = successful_tactics_with_states[target_index - 1]['step_number']

                self.logger.info(f"🎯 Target: index {target_index} → step_number {target_step_number}")
            else:
                target_step_number = 1  # Rollback to very beginning
                target_index = 0
                self.logger.info(f"🎯 Target: beginning (step_number 1)")
            
            # Log warnings for edge cases
            if rb_steps > current_step_count:
                self.logger.warning(f"⚠️ Requested {rb_steps} steps but only {current_step_count} available. Rolling back to step 1.")
                target_index = 0
                target_step_number = 1
                rollback_distance = current_step_count
            
            # For debugging
            if target_index > 0:
                kept_steps = [t['step_number'] for t in successful_tactics_with_states[:target_index]]
                removed_steps = [t['step_number'] for t in successful_tactics_with_states[target_index:]]
                self.logger.debug(f"📋 Keeping step_numbers: {kept_steps}")
                self.logger.debug(f"📋 Removing step_numbers: {removed_steps}")
            
            reasoning = f'Rollback by {rb_steps} step{"s" if rb_steps != 1 else ""}'
            
            # Step 2: Update proof tree - delete subtree beyond target step_number
            if self.proof_tree:
                self.logger.debug(f"🌳 Proof tree BEFORE rollback:")
                proof_tree_str_before = self.proof_tree.get_proof_tree_string()
                self.logger.debug(f"\n{proof_tree_str_before[:200]}...\n")
                
                tree_target_step = 0 if target_index == 0 else target_step_number
                tree_result = self.proof_tree.delete_subtree_by_step_number(tree_target_step)
                if tree_result:
                    self.logger.debug(f"🌳 Proof tree updated: kept step_number {target_step_number}, removed descendants")
                else:
                    self.logger.warning(f"⚠️ Failed to update proof tree for step_number {target_step_number}")
                
                self.logger.debug(f"🌳 Proof tree AFTER rollback:")
                proof_tree_str_after = self.proof_tree.get_proof_tree_string()
                self.logger.debug(f"\n{proof_tree_str_after[:200]}...\n")
            
            # Step 4: Rollback Coq proof state by popping steps
            if rollback_distance > 0:
                self.logger.info(f"🔙 Popping {rollback_distance} proof steps from Coq")
                
                # Get the current unproven proof from CoqInterface
                proof = self.coq.get_unproven_proof()
                if proof:
                    try:
                        for i in range(rollback_distance):
                            steps_before = len(proof.steps)
                            self.logger.debug(f"Step to pop: {proof.steps[-1].step}")
                            self.coq.proof_file.pop_step(proof)
                            steps_after = len(proof.steps)
                            if steps_before != steps_after + 1:
                                raise Exception(f"Error: Step count mismatch after pop_step(). Steps before: {steps_before}, Steps after: {steps_after}")
                    except Exception as pop_error:
                        self.logger.error(f"{pop_error}. Exiting early...")
                        exit(1) # Fail fast
                
                # Step 4b: Refresh CoqInterface's cached proof object
                # Get a fresh proof object that reflects the current file state
                self.coq.proof = self.coq.get_unproven_proof()
                self.coq._invalidate_goal_caches()
                if self.coq.proof:
                    self.logger.debug(f"🔄 Refreshed proof object: now has {len(self.coq.proof.steps)} steps")
                else:
                    self.logger.warning(f"⚠️ No proof object after rollback refresh")

                if self.proof_tree:
                    self.proof_tree.reorder_open_subgoals(
                        self.coq.get_subgoals()
                    )
            
            # Step 5: Record rollback in recorder if enabled
            if self.enable_recording and self.recorder:
                try:
                    self.recorder.record_rollback(
                        at_step=self.global_step_id,
                        rollback_steps=rollback_distance,
                        target_step=target_step_number,
                        reason=reason
                    )

                except Exception as record_error:
                    self.logger.warning(f"⚠️ Failed to record rollback: {record_error}")
            
            return {
                'success': True,
                'target_index': target_index,  # Index in successful_tactics list for slicing
                'target_step_number': target_step_number,  # Actual step number in proof tree
                'rollback_distance': rollback_distance,
                'message': f'Rolled back {rollback_distance} steps to step_number {target_step_number}',
                'source': 'llm',
                'reasoning': reasoning
            }
            
        except Exception as e:
            import traceback
            self.logger.error(f"💀 Exception during rollback execution: {e}")
            self.logger.error(f"📋 Rollback traceback: {traceback.format_exc()}")
            return {
                'success': False,
                'message': f'Rollback execution failed: {str(e)}'
            }


    def _provide_history_feedback(self, consecutive_errors: int) -> str:
        # Add suggestions from history ONCE per proof state
        if not self.context_manager.enable_history_context:
            return ""
        if consecutive_errors != self.max_errors + 1:
            return ""
        if not self.coq.get_goal_str():
            return ""
        
        clean_goal_str = clean_ansi_codes(self.coq.get_goal_str())
        feedback = ""

        # Suggest similar tactics
        similar_proof_states = self.context_manager.get_similar_history(clean_goal_str, n=5)
        if similar_proof_states:
            feedback += "\nHere are some tactics found in history, formatted as '<id>. <tactic> \\n <proof goal diff>':\n\n"
            for i, entry in enumerate(similar_proof_states, 1):
                tactic = clean_ansi_codes(str(entry.get('tactic', 'Unknown'))).strip()
                if tactic in ('', '{', '}', 'Unknown'):
                    continue
                goals_before = clean_ansi_codes(str(entry.get('goals_before', '')))
                diff_str = goal_diff(clean_goal_str, goals_before)
                feedback += f"   {i}. {tactic}\n{diff_str[:100]}{'...' if len(diff_str) > 100 else ''}\n"

        similar_hls = self.tactic_history.get_similar_helper_lemmas(clean_goal_str, n=3) if self.tactic_history else []
        if similar_hls:
            feedback += "\nHere are previously proved helper lemmas that may be relevant. Their proof will be applied automatically when you call `helper_lemma` with the same statement.\n\n"
            for i, hl in enumerate(similar_hls, 1):
                stmt = clean_ansi_codes(str(hl.get('assert_statement', ''))).strip()
                feedback += f"   {i}. {stmt}\n"

        return feedback

    def _refresh_helper_lemma_stack_from_history(self):
        """Rebuild helper-lemma nesting depth from applied tactic history."""
        depth = 0
        for state in self._tactics_with_states:
            tactic = state.get('tactic', '').strip()
            if tactic == '{':
                depth += 1
            elif tactic == '}':
                depth = max(0, depth - 1)
        self.helper_lemma_stack = ['{'] * min(depth, self.MAX_HELPER_LEMMA_DEPTH)


    def _try_hammer(self) -> bool:
        """
        Try to apply hammer to the current proof state.
        """
        success = self._apply_tactic("hammer.")
        if success:
            self.logger.info(f"🔧 Hammer applied successfully")
            return True
        else:
            hammer_error = self.coq.get_last_error()
            if "ATPs failed to find a proof" in hammer_error:
                self.logger.info(f"🔧 Hammer is not able to find a proof. Continuing...")
            else:
                self.logger.warning(f"🔧 Hammer failed with unknown error: {hammer_error}")
            return False
        
