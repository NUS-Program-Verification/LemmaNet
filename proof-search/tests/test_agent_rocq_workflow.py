"""Real Rocq workflow through the migrated proof-agent entry point."""

import asyncio
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from agent.proof_controller import ProofController
from backend.rocq.backend import CoqPytBackend
from backend.prover_backend import SourceLocation, TheoremIdentity

pytestmark = pytest.mark.integration


def run(coroutine):
    return asyncio.run(coroutine)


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
        self._commands = iter(("intros b; destruct b; reflexivity.",))

    def build_initial_prompt(self, _tree):
        return "prove the existing workflow"

    def get_action(self, *_args, **_kwargs):
        return {"type": "tactic", "content": next(self._commands)}, "call"

    def get_tactic(self, content, _tool_call_id):
        return content

    def get_similar_history(self, _goal, n=5):
        return []


def test_existing_rocq_workflow_runs_through_agent(tmp_path):
    if shutil.which("coq-lsp") is None or shutil.which("coqc") is None:
        pytest.skip("coq-lsp and coqc are required")
    source = (
        Path(__file__).parent.parent
        / "examples"
        / "example.v"
    ).resolve()
    original = source.read_text(encoding="utf-8")
    theorem = TheoremIdentity(
        SourceLocation(source, source.parent), "orb_true_l"
    )
    backend = CoqPytBackend(timeout=60)
    try:
        state = run(backend.open(theorem))
        context = DeterministicContext(backend, state)
        controller = ProofController(
            backend,
            state,
            context,
            max_steps=4,
            enable_recording=False,
            history_file=str(tmp_path / "history.json"),
        )
        controller._finish_proof = lambda _states: None

        assert run(controller.prove_theorem("orb_true_l"))
        assert controller.successful_tactics == ["intros b; destruct b; reflexivity."]
        certificate = run(controller.save_proof(tmp_path / source.name))
        assert certificate.commands[-1] == "Qed."
        subprocess.run(
            ["coqc", certificate.destination.name],
            check=True,
            cwd=certificate.destination.parent,
        )
        assert source.read_text(encoding="utf-8") == original
    finally:
        run(backend.close())
