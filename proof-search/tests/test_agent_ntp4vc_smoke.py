"""Deterministic NTP4VC Rocq smoke test through the proof agent."""

import asyncio
import os
import shutil
import subprocess
from pathlib import Path
from types import SimpleNamespace

import pytest

from agent.context_manager import ContextManager
from agent.proof_controller import ProofController
from backend.rocq.backend import CoqLibraryPath, CoqPytBackend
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


class ExactIContext:
    def __init__(self, backend, state):
        self.backend = backend
        self.backend_state = state
        self.chat_session = SimpleNamespace(messages=[], current_plan="")
        self.tactic_history = HistoryDouble()
        self.enable_history_context = False
        self.enable_context_search = False

    def build_initial_prompt(self, _tree):
        return "prove True deterministically"

    def get_action(self, *_args, **_kwargs):
        return {"type": "tactic", "content": "exact I."}, "deterministic"

    def get_tactic(self, content, _tool_call_id):
        return content

    def get_similar_history(self, _goal, n=5):
        return []


def test_ntp4vc_g4_runs_through_agent_without_model_call(tmp_path):
    if shutil.which("coq-lsp") is None or shutil.which("coqc") is None:
        pytest.skip("coq-lsp and coqc are required")
    root = Path("/workspace/NTP4VC")
    source_directory = (
        root / "data/why3/pearl/tests/func_literals_vcg/rocq"
    )
    source = source_directory / "func_literals_Top_g4.v"
    why3_library = root / "_build/default/generation/rocq/Why3"
    if not source.is_file() or not (why3_library / "Base.vo").is_file():
        pytest.skip("local NTP4VC case and built Why3 library are required")

    original = source.read_text(encoding="utf-8")
    theorem = TheoremIdentity(
        SourceLocation(source, source_directory), "g4"
    )
    mappings = (
        CoqLibraryPath(why3_library, "Why3"),
        CoqLibraryPath(source_directory, "tests.func_literals_vcg"),
    )
    backend = CoqPytBackend(timeout=60, library_paths=mappings)
    try:
        state = run(backend.open(theorem))
        context = ExactIContext(backend, state)
        controller = ProofController(
            backend,
            state,
            context,
            max_steps=2,
            enable_recording=False,
            history_file=str(tmp_path / "history.json"),
        )
        controller._finish_proof = lambda _states: None

        assert run(controller.prove_theorem("g4"))
        assert controller.successful_tactics == ["exact I."]

        certificate = run(controller.save_proof(tmp_path / source.name))
        subprocess.run(
            [
                "coqc",
                "-R",
                str(why3_library),
                "Why3",
                "-R",
                str(source_directory),
                "tests.func_literals_vcg",
                certificate.destination.name,
            ],
            check=True,
            cwd=certificate.destination.parent,
        )
        assert source.read_text(encoding="utf-8") == original
    finally:
        run(backend.close())


@pytest.mark.live_api
def test_ntp4vc_g4_with_single_live_model_request(tmp_path):
    if os.environ.get("LEMMANET_RUN_LIVE_API") != "1":
        pytest.skip("set LEMMANET_RUN_LIVE_API=1 to authorize a paid API request")
    api_key = os.environ.get("OPENAI_API_KEY")
    if not api_key:
        pytest.skip("OPENAI_API_KEY is required for the live model test")
    if shutil.which("coq-lsp") is None or shutil.which("coqc") is None:
        pytest.skip("coq-lsp and coqc are required")

    root = Path("/workspace/NTP4VC")
    source_directory = (
        root / "data/why3/pearl/tests/func_literals_vcg/rocq"
    )
    source = source_directory / "func_literals_Top_g4.v"
    why3_library = root / "_build/default/generation/rocq/Why3"
    if not source.is_file() or not (why3_library / "Base.vo").is_file():
        pytest.skip("local NTP4VC case and built Why3 library are required")

    original = source.read_text(encoding="utf-8")
    theorem = TheoremIdentity(
        SourceLocation(source, source_directory), "g4"
    )
    mappings = (
        CoqLibraryPath(why3_library, "Why3"),
        CoqLibraryPath(source_directory, "tests.func_literals_vcg"),
    )
    backend = CoqPytBackend(timeout=60, library_paths=mappings)
    try:
        state = run(backend.open(theorem))
        context = ContextManager(
            backend=backend,
            initial_state=state,
            model=os.environ.get(
                "LEMMANET_LIVE_MODEL", "openai/gpt-5.2-2025-12-11"
            ),
            temperature=0,
            api_key=api_key,
            max_tokens=256,
            timeout=120,
            history_file=str(tmp_path / "live_history.json"),
            enable_history_context=False,
            enable_context_search=False,
            enable_rollback=False,
            enable_helper_lemma=False,
            enable_caching=False,
            proof_plan=(
                "The current theorem is True. Immediately call the tactic "
                "tool with exact I. Do not plan or explain."
            ),
        )
        context.chat_session.tools = [context.chat_session.TACTIC_TOOL]
        controller = ProofController(
            backend,
            state,
            context,
            max_steps=1,
            enable_recording=False,
            history_file=str(tmp_path / "live_history.json"),
        )
        controller._finish_proof = lambda _states: None

        assert run(controller.prove_theorem("g4"))
        assert context.chat_session.api_call_count == 1
        assert controller.successful_tactics

        certificate = run(controller.save_proof(tmp_path / source.name))
        subprocess.run(
            [
                "coqc",
                "-R",
                str(why3_library),
                "Why3",
                "-R",
                str(source_directory),
                "tests.func_literals_vcg",
                certificate.destination.name,
            ],
            check=True,
            cwd=certificate.destination.parent,
        )
        assert source.read_text(encoding="utf-8") == original
    finally:
        run(backend.close())
