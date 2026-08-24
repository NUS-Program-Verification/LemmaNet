"""Real Lean workflow through the migrated proof-agent entry point."""

import asyncio
import os
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from agent.proof_controller import ProofController
from backend.lean.backend import LeanReplBackend, default_repl_path
from backend.prover_backend import SourceLocation, TheoremIdentity

pytestmark = pytest.mark.integration

LEAN_PROJECT = Path(
    os.environ.get("LEAN_PROJECT_ROOT", "/workspace/NTP4VC/data/why3")
)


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
        self._commands = iter(("exact ⟨h.2, h.1⟩",))

    def build_initial_prompt(self, _tree):
        return "prove the Lean workflow"

    def get_action(self, *_args, **_kwargs):
        return {"type": "tactic", "content": next(self._commands)}, "call"

    def get_tactic(self, content, _tool_call_id):
        return content

    def get_similar_history(self, _goal, n=5):
        return []


def test_existing_lean_workflow_runs_through_agent(tmp_path):
    if default_repl_path() is None:
        pytest.skip("the Lean REPL is required; run scripts/provers/setup_lean_repl.sh")
    if shutil.which("lake") is None:
        pytest.skip("lake is required for Lean integration tests")
    if not LEAN_PROJECT.is_dir():
        pytest.skip(f"the Lean project {LEAN_PROJECT} is required")

    source = tmp_path / "agent_workflow.lean"
    source.write_text(
        "import Mathlib.Tactic\n"
        "theorem agent_workflow (P Q : Prop) (h : P ∧ Q) : Q ∧ P\n"
        "  := sorry\n",
        encoding="utf-8",
    )
    original = source.read_text(encoding="utf-8")
    theorem = TheoremIdentity(
        SourceLocation(source, LEAN_PROJECT), "agent_workflow"
    )
    backend = LeanReplBackend(timeout=120)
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
        assert controller.successful_tactics == ["exact ⟨h.2, h.1⟩"]
        certificate = run(controller.save_proof(tmp_path / "saved.lean"))
        replay = subprocess.run(
            ["lake", "env", "lean", str(certificate.destination)],
            cwd=LEAN_PROJECT,
            capture_output=True,
            text=True,
            timeout=900,
        )
        assert replay.returncode == 0, replay.stdout + replay.stderr
        assert source.read_text(encoding="utf-8") == original
    finally:
        run(backend.close())
