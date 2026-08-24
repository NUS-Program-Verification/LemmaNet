"""Real Isabelle workflow through the migrated proof-agent entry point."""

import asyncio
import shutil
from pathlib import Path
from types import SimpleNamespace

import pytest

from agent.proof_controller import ProofController
from backend.isabelle.backend import IsabelleBackend
from backend.prover_backend import SourceLocation, TheoremIdentity

pytestmark = pytest.mark.integration


def run(coroutine):
    return asyncio.run(coroutine)


def require_isabelle():
    if shutil.which("isabelle") is None:
        pytest.skip("isabelle is required for Isabelle integration tests")
    pytest.importorskip(
        "isabelle_mcp",
        reason="isabelle-mcp is required; run scripts/provers/setup_isabelle_mcp.sh",
    )


class HistoryDouble:
    def add_successful_tactic(self, **_record):
        return None

    def get_similar_history(self, _goal, n=5):
        return []

    def get_similar_helper_lemmas(self, _goal, n=3):
        return []

    def find_helper_lemma_proof(self, _statement):
        return None


class DeterministicContext:
    def __init__(self, backend, state):
        self.backend = backend
        self.backend_state = state
        self.chat_session = SimpleNamespace(messages=[], current_plan="")
        self.tactic_history = HistoryDouble()
        self.enable_history_context = False
        self.enable_context_search = False
        self._commands = iter(("apply (simp add: fact0)",))

    def build_initial_prompt(self, _tree):
        return "prove the Isabelle workflow"

    def get_action(self, *_args, **_kwargs):
        return {"type": "tactic", "content": next(self._commands)}, "call"

    def get_tactic(self, content, _tool_call_id):
        return content

    def get_similar_history(self, _goal, n=5):
        return []


async def evaluated_without_errors(path: Path) -> bool:
    from isabelle_mcp import component
    from isabelle_mcp.evaluation import evaluate_to
    from isabelle_mcp.lsp_client import IsabelleLSPClient

    component.ensure_component()
    client = IsabelleLSPClient(logic="HOL", session_dirs=[])
    await client.start()
    await client.initialize()
    try:
        total = len(path.read_text(encoding="utf-8").splitlines())
        view = await evaluate_to(client, str(path), total)
        return not any(snapshot.error_count for snapshot in view.files)
    finally:
        await client.shutdown()


def test_existing_isabelle_workflow_runs_through_agent(tmp_path):
    require_isabelle()
    source = tmp_path / "AgentWorkflow.thy"
    source.write_text(
        "theory AgentWorkflow\n"
        "  imports Main\n"
        "begin\n"
        "theorem agent_workflow:\n"
        "  fixes P Q :: bool\n"
        '  assumes fact0: "P \\<and> Q"\n'
        '  shows "Q \\<and> P"\n'
        "  sorry\n"
        "end\n",
        encoding="utf-8",
    )
    original = source.read_text(encoding="utf-8")
    theorem = TheoremIdentity(
        SourceLocation(source, tmp_path), "agent_workflow"
    )
    backend = IsabelleBackend(logic="HOL", timeout=300)
    certificate_path = tmp_path / "Proved.thy"
    try:
        state = run(backend.open(theorem))
        context = DeterministicContext(backend, state)
        controller = ProofController(
            backend,
            state,
            context,
            max_steps=2,
            enable_recording=False,
            history_file=str(tmp_path / "history.json"),
        )
        controller._finish_proof = lambda _states: None

        assert run(controller.prove_theorem("agent_workflow"))
        assert controller.successful_tactics == ["apply (simp add: fact0)"]
        certificate = run(controller.save_proof(certificate_path))
        assert certificate.commands[-1] == "done"
        assert source.read_text(encoding="utf-8") == original
    finally:
        run(backend.close())

    assert run(evaluated_without_errors(certificate_path))
