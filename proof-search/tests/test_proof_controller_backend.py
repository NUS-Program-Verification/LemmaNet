"""Agent tests against the typed backend contract."""

import asyncio
from pathlib import Path
from types import SimpleNamespace

import pytest

from agent.context_search import ContextSearch
from agent.interactive_session import InteractiveSessionManager
from agent.proof_controller import ProofController
from tests.stub_backend import StubProverBackend
from backend.prover_backend import HelperLemmaSpec, SourceLocation, TheoremIdentity


def run(coroutine):
    return asyncio.run(coroutine)


class HistoryDouble:
    def __init__(self):
        self.tactics = []
        self.helpers = []

    def add_successful_tactic(self, **record):
        self.tactics.append(record)

    def add_successful_helper_lemma(self, **record):
        self.helpers.append(record)

    def find_helper_lemma_proof(self, _statement):
        return None

    def get_similar_helper_lemmas(self, _goal, n=3):
        return []

    def get_similar_history(self, _goal, n=5):
        return []

    def save_history(self):
        return None


class DeterministicContextManager:
    def __init__(self, backend, initial_state, decisions):
        self.backend = backend
        self.backend_state = initial_state
        self.decisions = list(decisions)
        self.chat_session = SimpleNamespace(messages=[], current_plan="")
        self.tactic_history = HistoryDouble()
        self.enable_history_context = True
        self.enable_context_search = True
        self.last_action_info = {}
        self.queries = []
        self.context_search = ContextSearch(backend)
        self.cost_exhausted = False

    def build_initial_prompt(self, _tree):
        return "initial"

    def get_action(self, *_args, **_kwargs):
        if not self.decisions:
            return {"type": "tactic", "content": "Abort."}, "call"
        return self.decisions.pop(0), "call"

    def cost_budget_exhausted(self):
        return self.cost_exhausted

    def get_tactic(self, content, _tool_call_id):
        return content

    async def handle_query_call(self, content, _tool_call_id):
        result = await self.backend.query(content)
        self.queries.append(result)
        return result.output

    def handle_plan_call(self, content, _tool_call_id):
        self.chat_session.current_plan = content
        return "plan recorded"

    def handle_helper_lemma_call(self, content, _tool_call_id):
        return HelperLemmaSpec(content["name"], content["statement"])

    def get_similar_history(self, goal, n=5):
        return self.tactic_history.get_similar_history(goal, n)


def theorem(tmp_path: Path) -> TheoremIdentity:
    source = tmp_path / "demo.stub"
    source.write_text("demo theorem source", encoding="utf-8")
    return TheoremIdentity(SourceLocation(source, tmp_path), "demo_theorem")


def make_controller(tmp_path, decisions):
    backend = StubProverBackend()
    identity = theorem(tmp_path)
    initial_state = run(backend.open(identity))
    context = DeterministicContextManager(backend, initial_state, decisions)
    controller = ProofController(
        backend,
        initial_state,
        context,
        max_steps=20,
        max_errors=2,
        enable_recording=False,
        history_file=str(tmp_path / "history.json"),
    )
    controller._finish_proof = lambda tactics: controller._record_successful_proof(
        tactics
    )
    return backend, context, controller


def tactic(command):
    return {"type": "tactic", "content": command}


def test_cost_budget_exhaustion_stops_without_applying_next_action(tmp_path):
    backend, context, controller = make_controller(
        tmp_path, [tactic("intro H.")]
    )
    context.cost_exhausted = True

    assert not run(controller.prove_theorem())
    assert controller.cost_budget_exhausted
    assert controller.termination_reason == "cost budget exhausted"
    assert run(backend.state()).revision == 0


def test_controller_construction_requires_backend(tmp_path):
    identity = theorem(tmp_path)
    backend = StubProverBackend()
    state = run(backend.open(identity))
    context = DeterministicContextManager(backend, state, [])

    with pytest.raises(TypeError):
        ProofController(object(), state, context, enable_recording=False)


def test_rejected_tactic_is_retried_and_completion_is_learned(tmp_path):
    decisions = [
        tactic("nonsense."),
        tactic("intro H."),
        tactic("split."),
        tactic("exact H.2."),
        tactic("exact H.1."),
    ]
    backend, _context, controller = make_controller(tmp_path, decisions)

    assert run(controller.prove_theorem("demo_theorem"))
    assert controller.failed_tactics == ["nonsense."]
    assert controller.successful_tactics == [
        "intro H.",
        "split.",
        "exact H.2.",
        "exact H.1.",
    ]
    assert len(controller.tactic_history.tactics) == 4
    assert run(backend.state()).is_complete


def test_context_query_preserves_state_and_agent_continues(tmp_path):
    decisions = [
        {"type": "query", "content": "Check and_comm."},
        tactic("intro H."),
        tactic("split."),
        tactic("exact H.2."),
        tactic("exact H.1."),
    ]
    backend, context, controller = make_controller(tmp_path, decisions)

    assert run(controller.prove_theorem())
    assert len(context.queries) == 1
    assert "and_comm" in context.queries[0].output
    assert controller.query_commands == ["Check and_comm."]


def test_plan_text_does_not_implicitly_give_up(tmp_path):
    decisions = [
        {"type": "plan", "content": "Do not abort; introduce the hypothesis."},
        tactic("intro H."),
        tactic("split."),
        tactic("exact H.2."),
        tactic("exact H.1."),
    ]
    _backend, _context, controller = make_controller(tmp_path, decisions)

    assert run(controller.prove_theorem())
    assert not controller.give_up


def test_abort_requires_confirmation(tmp_path):
    backend, _context, controller = make_controller(
        tmp_path, [tactic("Abort."), tactic("Abort.")]
    )

    assert not run(controller.prove_theorem())
    assert controller.give_up
    assert run(backend.state()).revision == 0
    assert controller.gen_step_count == 1


def test_successful_tactic_clears_abort_confirmation(tmp_path):
    decisions = [
        tactic("Abort."),
        tactic("intro H."),
        tactic("Abort."),
        tactic("split."),
        tactic("exact H.2."),
        tactic("exact H.1."),
    ]
    _backend, _context, controller = make_controller(tmp_path, decisions)

    assert run(controller.prove_theorem())
    assert not controller.give_up


def test_agent_chooses_rollback_and_replays_a_different_branch(tmp_path):
    decisions = [
        tactic("intro H."),
        tactic("split."),
        {"type": "rollback", "content": {"reason": "retry", "steps": 1}},
        tactic("split."),
        tactic("exact H.2."),
        tactic("exact H.1."),
    ]
    backend, _context, controller = make_controller(tmp_path, decisions)

    assert run(controller.prove_theorem())
    assert controller.state.is_complete
    assert [item["tactic"] for item in controller._tactics_with_states] == [
        "intro H.",
        "split.",
        "exact H.2.",
        "exact H.1.",
    ]


def test_controller_saves_certificate_only_to_explicit_target(tmp_path):
    decisions = [
        tactic("intro H."),
        tactic("split."),
        tactic("exact H.2."),
        tactic("exact H.1."),
    ]
    backend, _context, controller = make_controller(tmp_path, decisions)
    source = controller.state.theorem.source.path
    original = source.read_text(encoding="utf-8")

    assert run(controller.prove_theorem())
    destination = tmp_path / "saved.proof"
    certificate = run(controller.save_proof(destination))
    assert certificate.destination == destination
    assert source.read_text(encoding="utf-8") == original
    assert destination.exists()
    run(backend.close())


def test_context_search_uses_backend_query(tmp_path):
    backend = StubProverBackend()
    run(backend.open(theorem(tmp_path)))
    search = ContextSearch(backend)

    result = run(search.search("Check and_comm."))
    assert "and_comm" in result.content
    assert result.source == "prover_query"
    run(backend.close())


def test_interactive_tactic_query_and_rollback_use_backend(tmp_path, capsys):
    backend, _context, controller = make_controller(tmp_path, [])
    session = InteractiveSessionManager(controller)

    async def scenario():
        assert await controller._init_proof_session()
        await session._do_user_tactic("intro H.", silent=True)
        assert controller.state.revision == 1
        await session._do_search("Check and_comm.")
        await session._do_rollback(1)

    run(scenario())
    assert controller.state.revision == 0
    assert "and_comm" in capsys.readouterr().out
    run(backend.close())
