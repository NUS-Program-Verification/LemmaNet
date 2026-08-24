from __future__ import annotations

from pathlib import Path
from typing import Any, AsyncIterator, Dict, List, Optional

from agent import visualizer
from agent.context_manager import ContextManager
from agent.proof_tree import ProofTree
from agent.rendering import render_goals, render_hypotheses
from backend.prover_backend import (
    Checkpoint,
    CommandKind,
    CommandRejectedError,
    Goal,
    HelperLemmaCommands,
    ProofState,
    ProverBackend,
    ProverBackendError,
    SavedProofCertificate,
)
from utils.config import InteractiveConfig
from utils.coq_utils import goal_diff, hints_from_error, parse_assert_statement
from utils.logger import clean_ansi_codes, setup_logger
from utils.recorder import create_proof_recorder


class ProofController:
    """Agent-owned proof policy operating only on ProverBackend."""

    def __init__(
        self,
        backend: ProverBackend,
        initial_state: ProofState,
        context_manager: ContextManager,
        max_steps: int = 50,
        max_errors: int = 3,
        enable_recording: bool = True,
        enable_error_feedback: bool = True,
        enable_hammer: bool = False,
        max_context_search: int = 3,
        history_file: str = "tactic_history.json",
        recording_output_dir: str = "data/statistics",
        interactive: Optional[InteractiveConfig] = None,
    ) -> None:
        if not isinstance(backend, ProverBackend):
            raise TypeError("ProofController requires a ProverBackend")
        self.backend = backend
        self.state = initial_state
        self.context_manager = context_manager
        self.context_manager.backend_state = initial_state
        self.coq_chat_session = context_manager.chat_session
        self.max_steps = max_steps
        self.max_errors = max_errors
        self.max_context_search = max_context_search
        self.enable_error_feedback = enable_error_feedback
        self.enable_hammer = enable_hammer
        self.interactive = interactive or InteractiveConfig()
        self.logger = setup_logger("ProofController")

        self.is_successful = False
        self.give_up = False
        self.cost_budget_exhausted = False
        self.termination_reason: str | None = None
        self.proof_tree: ProofTree | None = None
        self.global_step_id = 0
        self.gen_step_count = 0
        self.successful_tactics: list[str] = []
        self.failed_tactics: list[str] = []
        self.query_commands: list[str] = []
        self._pending_hints: list[str] = []
        self._tactics_with_states: list[Dict[str, Any]] = []
        self._initial_checkpoint: Checkpoint | None = None
        self._last_error = ""

        self.helper_lemma_stack: list[HelperLemmaCommands] = []
        self.MAX_HELPER_LEMMA_DEPTH = 3

        self.enable_recording = enable_recording
        self.recorder = None
        if enable_recording:
            try:
                self.recorder = create_proof_recorder(
                    output_dir=recording_output_dir, auto_save=True
                )
            except Exception as error:
                self.logger.error(f"Failed to initialize proof recorder: {error}")
                self.enable_recording = False

        self.tactic_history = self._initialize_history(history_file)

    def _initialize_history(self, history_file: str):
        try:
            if self.context_manager.tactic_history:
                return self.context_manager.tactic_history
            from agent.history_recorder import TacticHistoryManager

            path = Path(history_file)
            if not path.is_absolute():
                path = Path(__file__).parent.parent / "data" / path
            path.parent.mkdir(parents=True, exist_ok=True)
            history = TacticHistoryManager(str(path))
            self.context_manager.tactic_history = history
            return history
        except Exception as error:
            self.logger.error(f"Failed to initialize tactic history: {error}")
            return None

    def _set_state(self, state: ProofState) -> None:
        self.state = state
        self.context_manager.backend_state = state

    def goals(self) -> str:
        renderer = getattr(self.context_manager, "render_goals", None)
        return renderer(self.state) if renderer is not None else render_goals(self.state)

    def hypotheses(self) -> str:
        renderer = getattr(self.context_manager, "render_hypotheses", None)
        return (
            renderer(self.state)
            if renderer is not None
            else render_hypotheses(self.state)
        )

    def subgoals(self) -> tuple[Goal, ...]:
        return self.state.goals

    def last_error(self) -> str:
        return self._last_error

    async def _init_proof_session(self, theorem_name: str | None = None) -> bool:
        self._set_state(await self.backend.state())
        self.current_theorem_name = theorem_name or self.state.theorem.name
        if self.state.is_complete:
            self.logger.error("The selected theorem is already complete")
            return False

        self.is_successful = False
        self.give_up = False
        self.cost_budget_exhausted = False
        self.termination_reason = None
        self.global_step_id = 0
        self.gen_step_count = 0
        self.successful_tactics = []
        self.failed_tactics = []
        self.query_commands = []
        self._pending_hints = []
        self._tactics_with_states = []
        self.helper_lemma_stack = []
        self._last_error = ""
        self._initial_checkpoint = await self.backend.checkpoint()

        if self.enable_recording and self.recorder:
            self.recorder.start_proof_recording(
                proof_file=self.state.theorem.source.path,
                theorem_name=self.current_theorem_name,
                metadata={"max_steps": self.max_steps, "controller_version": "2.0"},
            )
            self.recorder.start_proving_time()

        self._init_proof_tree()
        return True

    def _finish_proof(self, tactics_with_states: List[Dict[str, Any]]) -> None:
        if self.is_successful:
            self._record_successful_proof(tactics_with_states)

        if self.proof_tree is not None:
            source_directory = self.state.theorem.source.path.parent
            prefix = f"{self.current_theorem_name}_"
            try:
                self.proof_tree.save_to_png(
                    str(source_directory / "proof_tree_final"), prefix=prefix
                )
                self.proof_tree.save_to_json(
                    str(source_directory / "proof_tree_final.json"), prefix=prefix
                )
            except Exception as error:
                self.logger.warning(f"Could not save proof-tree output: {error}")

        if self.enable_recording and self.recorder:
            message = (
                "Proof completed"
                if self.is_successful
                else "Cost budget exhausted"
                if self.cost_budget_exhausted
                else "Max steps reached"
                if self.gen_step_count >= self.max_steps
                else "Proof aborted"
                if self.give_up
                else "Unable to proceed"
            )
            self.recorder.end_proof_recording(
                success=self.is_successful,
                message=message,
                final_stats={
                    "successful_tactics": len(self.successful_tactics),
                    "failed_tactics": len(self.failed_tactics),
                    "query_commands": len(self.query_commands),
                    "steps_taken": self.global_step_id,
                    "steps_to_completion": (
                        self.gen_step_count if self.is_successful else None
                    ),
                    "successful_tactics_list": self.successful_tactics,
                    "query_commands_list": self.query_commands,
                },
            )

    async def prove_theorem(self, theorem_name: str | None = None) -> bool:
        if not await self._init_proof_session(theorem_name):
            return False
        async for _ in self.step_generator():
            pass
        self._finish_proof(self._tactics_with_states)
        return self.is_successful

    async def main_loop(self) -> List[Dict[str, Any]]:
        async for _ in self.step_generator():
            pass
        return self._tactics_with_states

    async def step_generator(self) -> AsyncIterator[Dict[str, Any]]:
        consecutive_queries = 0
        consecutive_errors = 0
        error_tactics: list[str] = []
        abort_pending = False
        tool_call_id = None
        last_tool_success = False
        role = "user"
        assert self.proof_tree is not None
        prompt = self.context_manager.build_initial_prompt(
            self.proof_tree.get_proof_tree_string()
        )

        def clear_error_tracking() -> None:
            nonlocal consecutive_queries, consecutive_errors, abort_pending
            consecutive_queries = 0
            consecutive_errors = 0
            error_tactics.clear()
            abort_pending = False

        while self.gen_step_count < self.max_steps:
            if self.global_step_id > self.max_steps * (self.max_context_search + 1):
                self.gen_step_count = self.max_steps
                break

            if self._pending_hints:
                hints = "\n".join(f"- {hint}" for hint in self._pending_hints)
                prompt += f"\n\n## USER GUIDANCE:\n{hints}\n"
                self._pending_hints.clear()

            self.global_step_id += 1
            proof_state = self._build_proof_state()
            decision, tool_call_id = self.context_manager.get_action(
                prompt,
                role=role,
                tool_call_id=tool_call_id,
                tool_success=last_tool_success,
            )
            budget_check = getattr(
                self.context_manager, "cost_budget_exhausted", lambda: False
            )
            exhausted = (
                budget_check() if callable(budget_check) else bool(budget_check)
            )
            if exhausted:
                self.cost_budget_exhausted = True
                self.termination_reason = "cost budget exhausted"
                self.logger.warning("Cost budget exhausted")
                break
            if decision is None:
                consecutive_errors += 1
                prompt = "Failed to parse the response. Call one available function."
                tool_call_id = None
                role = "user"
                if consecutive_errors > self.max_errors:
                    break
                continue

            decision_type = decision.get("type")
            decision_content = decision.get("content")
            role = "tool"
            last_tool_success = False

            if decision_type == "plan":
                prompt = self.context_manager.handle_plan_call(
                    decision_content, tool_call_id
                )
                last_tool_success = True
                print(visualizer.render_action("plan", decision_content))
                continue

            if decision_type == "query":
                consecutive_queries += 1
                if consecutive_queries > self.max_context_search:
                    prompt = "The context-query limit was reached. Choose another action."
                    continue
                if self.query_commands and decision_content == self.query_commands[-1]:
                    prompt = "That query was just run. Use a different query."
                    continue
                self.query_commands.append(decision_content)
                prompt = await self.context_manager.handle_query_call(
                    decision_content, tool_call_id
                )
                print(visualizer.render_action("query", decision_content))
                continue

            if decision_type == "rollback":
                self.gen_step_count += 1
                data = decision_content
                result = await self._execute_rollback(
                    [item for item in self._tactics_with_states if item.get("source") != "user"],
                    data.get("reason", "No reason provided"),
                    data.get("steps", 1),
                )
                if result["success"]:
                    target_index = result["target_index"]
                    if target_index:
                        target_step = result["target_step_number"]
                        self._tactics_with_states[:] = [
                            item
                            for item in self._tactics_with_states
                            if item["step_number"] <= target_step
                        ]
                    else:
                        self._tactics_with_states.clear()
                    self._refresh_helper_lemma_stack_from_history()
                    clear_error_tracking()
                    last_tool_success = True
                    prompt = (
                        f"Rollback completed by {result['rollback_distance']} step(s).\n\n"
                        f"## CURRENT PROOF TREE:\n"
                        f"{self.proof_tree.get_proof_tree_string()}"
                    )
                else:
                    prompt = f"Rollback failed: {result['message']}"
                yield {
                    "type": "rollback",
                    "success": result["success"],
                    "distance": result.get("rollback_distance", 0),
                }
                continue

            if decision_type == "helper_lemma":
                self.gen_step_count += 1
                if len(self.helper_lemma_stack) >= self.MAX_HELPER_LEMMA_DEPTH:
                    yield self._failed_step(
                        "helper_lemma",
                        "Maximum helper lemma depth reached",
                        proof_state["goals"],
                    )
                    continue
                helper_spec = self.context_manager.handle_helper_lemma_call(
                    decision_content, tool_call_id
                )
                helper_result = await self.open_helper_lemma(
                    helper_spec,
                    source="agent",
                    purpose=decision_content.get("purpose", ""),
                )
                tactic = helper_result["assert_statement"]
                if not helper_result["success"]:
                    consecutive_errors += 1
                    self.failed_tactics.append(tactic)
                    prompt = self._rejection_prompt(
                        tactic, consecutive_errors, helper=True
                    )
                    yield self._failed_step(
                        tactic, helper_result["error"], proof_state["goals"]
                    )
                    continue
                clear_error_tracking()
                last_tool_success = True
                replayed = helper_result["replayed"]
                prompt = (
                    "Helper lemma replayed from history."
                    if replayed
                    else "Helper lemma opened. Prove the focused subgoal."
                )
                yield self._successful_step(tactic)
                continue

            if decision_type != "tactic":
                prompt = f"Invalid function call: {decision_type}"
                continue

            self.gen_step_count += 1
            tactic = self.context_manager.get_tactic(
                decision_content, tool_call_id
            )
            command_kind = self.backend.classify_command(tactic)
            if command_kind is CommandKind.ABORT:
                if not abort_pending:
                    abort_pending = True
                    self.gen_step_count -= 1
                    prompt = (
                        "You requested to abort the proof. If the goal is truly "
                        "unprovable or there is no way forward, submit the abort "
                        "command once more to give up. Otherwise, try a different "
                        "tactic, revise the plan, query the prover, or roll back."
                    )
                    continue
                self.give_up = True
                break
            if command_kind is CommandKind.UNSOUND_COMPLETION:
                consecutive_errors += 1
                yield self._failed_step(
                    tactic, "Incomplete proof commands are not allowed", self.goals()
                )
                continue
            if tactic in error_tactics:
                consecutive_errors += 1
                yield self._failed_step(
                    tactic, "Repeated failed tactic", self.goals()
                )
                continue

            accepted = await self._apply_and_record(tactic, source="agent")
            print(visualizer.render_action("tactic", tactic, accepted))
            applied_tactic = tactic
            if not accepted:
                consecutive_errors += 1
                error_tactics.append(tactic)
                self.failed_tactics.append(tactic)
                failed_error = self._last_error
                automation = self.backend.automation_command()
                if (
                    consecutive_errors == self.max_errors + 1
                    and self.enable_hammer
                    and automation is not None
                ):
                    accepted = await self._apply_and_record(
                        automation, source="agent"
                    )
                    applied_tactic = automation
                if not accepted:
                    prompt = self._rejection_prompt(tactic, consecutive_errors)
                    yield self._failed_step(tactic, failed_error, proof_state["goals"])
                    continue

            clear_error_tracking()
            last_tool_success = True
            if self.state.is_complete:
                self.is_successful = True
                yield self._successful_step(applied_tactic)
                break

            if self.helper_lemma_stack:
                closed = await self.close_helper_lemma_if_complete(source="agent")
                if closed is not None:
                    prompt = (
                        "Helper lemma completed. Returned to the parent proof.\n\n"
                        f"## CURRENT PROOF TREE:\n"
                        f"{self.proof_tree.get_proof_tree_string()}\n"
                        f"Hypotheses: {self.hypotheses() or 'None'}"
                    )
                    yield self._successful_step(applied_tactic)
                    continue

            prompt = (
                f"Tactic '{applied_tactic}' applied successfully.\n\n"
                f"## CURRENT PROOF TREE:\n"
                f"{self.proof_tree.get_proof_tree_string()}\n"
                f"Hypotheses: {self.hypotheses() or 'None'}"
            )
            yield self._successful_step(applied_tactic)

        yield {
            "type": "done",
            "success": self.is_successful,
            "reason": self.termination_reason,
        }

    async def _apply_tactic(self, tactic: str) -> bool:
        """Apply one command and retain typed rejection feedback."""
        try:
            result = await self.backend.apply(tactic)
        except CommandRejectedError as error:
            self._set_state(error.state)
            self._last_error = (
                error.feedback[0].message if error.feedback else str(error)
            )
            return False
        self._set_state(result.state)
        self._last_error = ""
        return True

    async def _apply_and_record(self, tactic: str, *, source: str) -> bool:
        before = self.state
        if not await self._apply_tactic(tactic):
            return False
        self.global_step_id += 1
        record = self._handle_successful_tactic(
            tactic,
            before.goals,
            self.state.goals,
            (
                self.context_manager.render_goals(before)
                if hasattr(self.context_manager, "render_goals")
                else render_goals(before)
            ),
            self.goals(),
            (
                self.context_manager.render_hypotheses(before)
                if hasattr(self.context_manager, "render_hypotheses")
                else render_hypotheses(before)
            ),
            self.hypotheses(),
        )
        record["source"] = source
        record["checkpoint"] = await self.backend.checkpoint()
        self._tactics_with_states.append(record)
        return True

    def helper_lemma_enabled(self) -> bool:
        """Return whether helper lemmas are enabled for this proof run."""
        return self.context_manager.enable_helper_lemma

    def helper_lemma_context(self) -> List[Dict[str, Any]]:
        """Describe open helper scopes, outermost first."""
        stack: List[Dict[str, Any]] = []
        for index, state in enumerate(self._tactics_with_states):
            scope = state.get("helper_scope")
            commands = state.get("helper_commands")
            if scope == "open" and isinstance(commands, HelperLemmaCommands):
                name, statement = parse_assert_statement(commands.declaration)
                stack.append({
                    "assert_statement": commands.declaration,
                    "name": name,
                    "statement": statement,
                    "brace_index": index,
                })
            elif scope == "close" and stack:
                stack.pop()
        return stack

    async def open_helper_lemma(
        self,
        spec: HelperLemmaSpec,
        *,
        source: str = "agent",
        purpose: str = "",
    ) -> Dict[str, Any]:
        """Open an agent-selected helper scope and replay a cached proof if found."""
        commands = self.backend.helper_lemma_commands(spec)
        result: Dict[str, Any] = {
            "success": False,
            "error": "",
            "depth_exceeded": False,
            "replayed": False,
            "depth": len(self.helper_lemma_stack),
            "assert_statement": commands.declaration,
            "name": spec.name,
            "statement": spec.statement,
            "purpose": purpose,
            "goals_after": self.goals(),
            "hypotheses_after": self.hypotheses(),
        }
        if not self.helper_lemma_enabled():
            result["error"] = "Helper lemmas are disabled"
            return result
        if len(self.helper_lemma_stack) >= self.MAX_HELPER_LEMMA_DEPTH:
            result["depth_exceeded"] = True
            result["error"] = (
                "Maximum helper lemma nesting depth "
                f"({self.MAX_HELPER_LEMMA_DEPTH}) reached"
            )
            return result
        if self.recorder:
            self.recorder.record_helper_lemma(commands.declaration)
        if not await self._apply_and_record(commands.declaration, source=source):
            result["error"] = self._last_error
            return result
        if not await self._apply_and_record(commands.open_scope, source=source):
            error = self._last_error
            if not await self.rollback(1, reason="Helper scope failed to open"):
                raise ProverBackendError(
                    "backend rejected helper scope and rollback failed"
                )
            result["error"] = error
            return result
        self._tactics_with_states[-1].update(
            helper_scope="open", helper_commands=commands
        )
        self.helper_lemma_stack.append(commands)
        cached = (
            self.tactic_history.find_helper_lemma_proof(commands.declaration)
            if self.tactic_history
            else None
        )
        replayed = bool(cached) and await self._replay_helper_lemma_proof(
            cached, source=source
        )
        result.update(
            success=True,
            replayed=replayed,
            depth=len(self.helper_lemma_stack),
            goals_after=self.goals(),
            hypotheses_after=self.hypotheses(),
        )
        return result

    async def close_helper_lemma_if_complete(
        self, *, source: str = "agent", record: bool = True
    ) -> Dict[str, Any] | None:
        """Close the innermost helper scope when its native close command applies."""
        if not self.helper_lemma_stack:
            return None
        commands = self.helper_lemma_stack[-1]
        if not await self._apply_and_record(commands.close_scope, source=source):
            self._last_error = ""
            return None
        self._tactics_with_states[-1].update(
            helper_scope="close", helper_commands=commands
        )
        self.helper_lemma_stack.pop()
        if record:
            self._record_last_helper_lemma()
        name, _ = parse_assert_statement(commands.declaration)
        return {
            "assert_statement": commands.declaration,
            "name": name,
            "recorded": record,
            "goals_after": self.goals(),
            "hypotheses_after": self.hypotheses(),
        }

    async def abandon_helper_lemma(self) -> Dict[str, Any]:
        """Roll back the innermost helper scope, including its declaration."""
        open_lemmas = self.helper_lemma_context()
        if not open_lemmas:
            return {
                "success": False,
                "message": "Not inside a helper lemma sub-proof.",
            }
        helper = open_lemmas[-1]
        declaration_index = max(0, helper["brace_index"] - 1)
        rollback_steps = len(self._tactics_with_states) - declaration_index
        success = await self.rollback(
            rollback_steps, reason="Abandon helper lemma sub-proof"
        )
        return {
            "success": success,
            "message": "" if success else self._last_error,
            "rollback_distance": rollback_steps if success else 0,
            "assert_statement": helper["assert_statement"],
            "name": helper["name"],
        }

    async def apply_user_tactic(
        self,
        tactic: str,
        *,
        record_helper_lemma: bool = True,
        allow_unsound: bool = False,
    ) -> bool:
        tactic = tactic.strip()
        if (
            self.backend.classify_command(tactic)
            is CommandKind.UNSOUND_COMPLETION
            and not allow_unsound
        ):
            self._last_error = "Incomplete proof commands are not allowed"
            return False
        accepted = await self._apply_and_record(tactic, source="user")
        if not accepted:
            return False
        if self.helper_lemma_stack:
            await self.close_helper_lemma_if_complete(
                source="user", record=record_helper_lemma
            )
        if self.state.is_complete and not self.helper_lemma_stack:
            self.is_successful = True
        return True

    async def save_proof(
        self, destination: Path, *, overwrite: bool = False
    ) -> SavedProofCertificate:
        return await self.backend.save_proof(destination, overwrite=overwrite)

    async def _execute_rollback(
        self,
        history: List[Dict[str, Any]],
        reason: str,
        rb_steps: int,
    ) -> Dict[str, Any]:
        if not history:
            return {"success": False, "message": "No successful tactics to roll back"}
        if rb_steps <= 0:
            return {"success": False, "message": "Rollback steps must be positive"}

        target_index = max(0, len(history) - rb_steps)
        if target_index and history[target_index].get("helper_scope") == "open":
            target_index -= 1
        rollback_distance = len(history) - target_index
        target_step = history[target_index - 1]["step_number"] if target_index else 0
        checkpoint = (
            history[target_index - 1]["checkpoint"]
            if target_index
            else self._initial_checkpoint
        )
        if checkpoint is None:
            return {"success": False, "message": "Initial checkpoint is unavailable"}

        try:
            self._set_state(await self.backend.rollback(checkpoint))
        except ProverBackendError as error:
            return {"success": False, "message": str(error)}

        if self.proof_tree is not None:
            self.proof_tree.delete_subtree_by_step_number(target_step)
        if self.recorder:
            self.recorder.record_rollback(
                at_step=self.global_step_id,
                rollback_steps=rollback_distance,
                target_step=target_step,
                reason=reason,
            )
        return {
            "success": True,
            "target_index": target_index,
            "target_step_number": target_step,
            "rollback_distance": rollback_distance,
            "message": f"Rolled back {rollback_distance} steps",
        }

    async def rollback(self, steps: int, *, reason: str = "User rollback") -> bool:
        result = await self._execute_rollback(
            self._tactics_with_states, reason, steps
        )
        if not result["success"]:
            self._last_error = result["message"]
            return False
        self._tactics_with_states[:] = self._tactics_with_states[
            : result["target_index"]
        ]
        self._refresh_helper_lemma_stack_from_history()
        return True

    def _init_proof_tree(self) -> None:
        self.proof_tree = ProofTree()
        goals = self.goals()
        hypotheses = self.hypotheses()
        self.proof_tree.add_node(
            tactic="proof start",
            goals_before=goals,
            goals_after=goals,
            hypotheses_before=hypotheses,
            hypotheses_after=hypotheses,
            step_number=0,
            subgoals_after=self.subgoals(),
        )

    def _handle_successful_tactic(
        self,
        tactic,
        subgoals_before,
        subgoals_after,
        goals_before,
        goals_after,
        hypotheses_before,
        hypotheses_after,
    ) -> Dict[str, Any]:
        self.successful_tactics.append(tactic)
        assert self.proof_tree is not None
        if len(subgoals_after) > len(subgoals_before):
            self.proof_tree.add_branching_node(
                tactic=tactic,
                goals_before=goals_before,
                goals_after=goals_after,
                hypotheses_before=hypotheses_before,
                hypotheses_after=hypotheses_after,
                step_number=self.global_step_id,
                subgoals=list(subgoals_after),
            )
        else:
            self.proof_tree.attach_to_correct_subgoal(
                tactic=tactic,
                goals_before=goals_before,
                goals_after=goals_after,
                hypotheses_before=hypotheses_before,
                hypotheses_after=hypotheses_after,
                step_number=self.global_step_id,
                subgoals_before=list(subgoals_before),
                subgoals_after=list(subgoals_after),
            )
        if self.recorder:
            self.recorder.update_proof_statistics(
                successful_tactics=len(self.successful_tactics),
                failed_tactics=len(self.failed_tactics),
                query_commands=len(self.query_commands),
                total_steps=self.global_step_id,
            )
        return {
            "tactic": tactic,
            "goals_before": goals_before.strip(),
            "goals_after": goals_after.strip(),
            "hypotheses_before": hypotheses_before.strip(),
            "hypotheses_after": hypotheses_after.strip(),
            "step_number": self.global_step_id,
        }

    async def _replay_helper_lemma_proof(
        self, tactics: List[str], *, source: str = "agent"
    ) -> bool:
        if not self.helper_lemma_stack:
            return False
        helper_commands = self.helper_lemma_stack[-1]
        if not tactics or tactics[-1] != helper_commands.close_scope:
            return False
        for tactic in tactics:
            if not await self._apply_and_record(tactic, source=source):
                return False
        self._tactics_with_states[-1].update(
            helper_scope="close", helper_commands=helper_commands
        )
        self.helper_lemma_stack.pop()
        return True

    def _record_last_helper_lemma(self) -> None:
        """Record the helper scope closed by the most recent command."""
        if not self._tactics_with_states:
            return
        close_index = len(self._tactics_with_states) - 1
        nested = 0
        open_index: int | None = None
        for index in range(close_index - 1, -1, -1):
            scope = self._tactics_with_states[index].get("helper_scope")
            if scope == "close":
                nested += 1
            elif scope == "open":
                if nested == 0:
                    open_index = index
                    break
                nested -= 1
        if open_index is None or open_index == 0:
            return
        assertion = self._tactics_with_states[open_index - 1]
        proof = self._tactics_with_states[open_index + 1 : close_index + 1]
        self._record_successful_helper_lemma(assertion, proof)

    def _record_successful_helper_lemma(
        self, assert_state: Dict[str, Any], proof_states: List[Dict[str, Any]]
    ) -> None:
        if not self.tactic_history:
            return
        self.tactic_history.add_successful_helper_lemma(
            assert_statement=assert_state["tactic"],
            proof_tactics=[state["tactic"] for state in proof_states],
            theorem_name=self.current_theorem_name,
        )

    def _record_successful_proof(
        self, tactics_with_states: List[Dict[str, Any]]
    ) -> None:
        if not self.tactic_history:
            return
        for state in tactics_with_states:
            self.tactic_history.add_successful_tactic(
                tactic=state["tactic"],
                goals_before=state["goals_before"],
                goals_after=state["goals_after"],
                hypotheses_before=state["hypotheses_before"],
                hypotheses_after=state["hypotheses_after"],
                theorem_name=self.current_theorem_name,
                step_number=state["step_number"],
                source=state.get("source", "agent"),
            )

    def _build_proof_state(self) -> Dict[str, Any]:
        return {
            "goals": self.goals(),
            "hypotheses": self.hypotheses(),
            "step_number": self.global_step_id,
            "successful_tactics": self.successful_tactics[-5:],
            "failed_tactics": self.failed_tactics[-3:],
        }

    def _rejection_prompt(
        self, tactic: str, consecutive_errors: int, *, helper: bool = False
    ) -> str:
        kind = "Helper lemma" if helper else "Tactic"
        prompt = f"{kind} application failed with error: {self._last_error}\n"
        if self.enable_error_feedback:
            prompt += hints_from_error(tactic, self._last_error)
        if consecutive_errors > self.max_errors:
            prompt += "\nConsider a context query, rollback, or a different plan."
        return prompt + self._provide_history_feedback(consecutive_errors)

    def _provide_history_feedback(self, consecutive_errors: int) -> str:
        if (
            not self.context_manager.enable_history_context
            or consecutive_errors != self.max_errors + 1
            or not self.goals()
        ):
            return ""
        current_goal = clean_ansi_codes(self.goals())
        feedback = ""
        similar = self.context_manager.get_similar_history(current_goal, n=5)
        if similar:
            feedback += "\nPreviously successful tactics for similar goals:\n"
            for index, entry in enumerate(similar, 1):
                tactic = clean_ansi_codes(str(entry.get("tactic", ""))).strip()
                if (
                    not tactic
                    or self.backend.classify_command(tactic)
                    is CommandKind.STRUCTURAL
                ):
                    continue
                previous_goal = clean_ansi_codes(
                    str(entry.get("goals_before", ""))
                )
                feedback += (
                    f"{index}. {tactic}\n"
                    f"{goal_diff(current_goal, previous_goal)[:100]}\n"
                )
        if self.tactic_history:
            helper_lemmas = self.tactic_history.get_similar_helper_lemmas(
                current_goal, n=3
            )
            if helper_lemmas:
                feedback += "\nPreviously proved helper lemmas:\n"
                for index, item in enumerate(helper_lemmas, 1):
                    feedback += f"{index}. {item.get('assert_statement', '')}\n"
        return feedback

    def _refresh_helper_lemma_stack_from_history(self) -> None:
        stack: list[HelperLemmaCommands] = []
        for state in self._tactics_with_states:
            scope = state.get("helper_scope")
            commands = state.get("helper_commands")
            if scope == "open" and isinstance(commands, HelperLemmaCommands):
                stack.append(commands)
            elif scope == "close" and stack:
                stack.pop()
        self.helper_lemma_stack = stack[-self.MAX_HELPER_LEMMA_DEPTH :]

    def _successful_step(self, tactic: str) -> Dict[str, Any]:
        return {
            "type": "tactic",
            "tactic": tactic,
            "success": True,
            "error": None,
            "goals_after": self.goals(),
            "proof_complete": self.state.is_complete,
        }

    @staticmethod
    def _failed_step(
        tactic: str, error: str, goals_after: str
    ) -> Dict[str, Any]:
        return {
            "type": "tactic",
            "tactic": tactic,
            "success": False,
            "error": error,
            "goals_after": goals_after,
            "proof_complete": False,
        }

    def _cleanup_large_states(self) -> None:
        if (
            self.coq_chat_session
            and hasattr(self.coq_chat_session, "messages")
            and len(self.coq_chat_session.messages) > 20
        ):
            self.coq_chat_session.messages = self.coq_chat_session.messages[-20:]
        if len(self.query_commands) > 10:
            self.query_commands = self.query_commands[-10:]
