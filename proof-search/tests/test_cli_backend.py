"""CLI backend selection and cleanup tests."""

import argparse
import asyncio
import logging
from pathlib import Path
from types import SimpleNamespace

import pytest

import main
from backend.lean.backend import LeanReplBackend
from backend.factory import UnknownBackendError, create_backend
from tests.stub_backend import StubProverBackend
from backend.prover_backend import LifecycleState
from utils.config import ProofAgentConfig


def run(coroutine):
    return asyncio.run(coroutine)


def make_args(source: Path):
    return argparse.Namespace(
        proof_file=str(source),
        theorem="demo_theorem",
        backend=None,
        library_path=None,
        coqproject_option=None,
        lean_repl=None,
        lean_project=None,
        isabelle_logic=None,
        isabelle_session_dir=None,
        workspace=None,
        plan=None,
        local_session_caching=False,
        interactive=False,
        save_proof=None,
        overwrite=False,
        max_steps=None,
        log_level=None,
        config=None,
    )


class HistoryDouble:
    def save_history(self):
        return None


class ContextDouble:
    def __init__(self, **options):
        self.backend = options["backend"]
        self.backend_state = options["initial_state"]
        self.chat_session = SimpleNamespace(messages=[], current_plan="")
        self.tactic_history = HistoryDouble()
        self.enable_history_context = False
        self.enable_context_search = False


def source_file(tmp_path: Path) -> Path:
    source = tmp_path / "demo.lean"
    source.write_text(
        "theorem demo_theorem : True := by\n  trivial\n",
        encoding="utf-8",
    )
    return source


def test_factory_builds_lean_from_backend_options(tmp_path):
    repl = tmp_path / "repl"
    repl.write_text("", encoding="utf-8")
    project = tmp_path / "project"
    project.mkdir()
    backend = create_backend(
        "lean",
        timeout=45,
        options={
            "repl_path": str(repl),
            "project_root": str(project),
            "open_timeout": 600,
            "max_heartbeats": 123_456,
            "automation": "simp_all",
        },
    )
    assert isinstance(backend, LeanReplBackend)
    assert backend._repl_path == repl
    assert backend._project_root == project
    assert backend._timeout == 45
    assert backend._open_timeout == 600
    assert backend._max_heartbeats == 123_456
    assert backend.automation_command() == "simp_all"


def test_factory_rejects_unknown_backends():
    with pytest.raises(UnknownBackendError):
        create_backend("unknown")


def test_cli_selects_the_lean_project_as_the_workspace(tmp_path):
    source = source_file(tmp_path)
    project = tmp_path / "lake_project"
    project.mkdir()
    args = make_args(source)
    args.backend = "lean"
    args.lean_project = project
    config = ProofAgentConfig.default()
    captured = {}
    backend = StubProverBackend()

    def builder(name, **kwargs):
        captured.update(name=name, **kwargs)
        return backend

    components = run(
        main.initialize_components(
            args, config, SimpleNamespace(info=lambda *_args: None),
            backend_builder=builder,
            context_manager_factory=ContextDouble,
        )
    )
    assert captured["name"] == "lean"
    assert captured["workspace"] == project.resolve()
    assert captured["options"]["project_root"] == project
    run(main.cleanup_components(
        components, SimpleNamespace(warning=lambda *_args: None)
    ))


def test_initialize_and_cleanup_use_selected_backend(tmp_path):
    source = source_file(tmp_path)
    config = ProofAgentConfig.default()
    config.enable_recording = False
    captured = {}
    backend = StubProverBackend()

    def builder(name, **options):
        captured["name"] = name
        captured.update(options)
        return backend

    components = run(
        main.initialize_components(
            make_args(source),
            config,
            SimpleNamespace(info=lambda *_args: None),
            backend_builder=builder,
            context_manager_factory=ContextDouble,
        )
    )
    assert captured["name"] == "lean"
    assert components["controller"].backend is backend
    assert backend.lifecycle is LifecycleState.OPEN

    logger = SimpleNamespace(warning=lambda *_args: None)
    run(main.cleanup_components(components, logger))
    assert backend.lifecycle is LifecycleState.CLOSED


def test_partial_construction_failure_closes_backend(tmp_path):
    source = source_file(tmp_path)
    config = ProofAgentConfig.default()
    backend = StubProverBackend()

    def builder(_name, **_options):
        return backend

    def fail_context(**_options):
        raise RuntimeError("construction failed")

    with pytest.raises(RuntimeError):
        run(
            main.initialize_components(
                make_args(source),
                config,
                SimpleNamespace(info=lambda *_args: None),
                backend_builder=builder,
                context_manager_factory=fail_context,
            )
        )
    assert backend.lifecycle is LifecycleState.CLOSED


def test_cli_exposes_only_implemented_backend_choices():
    assert main.parse_arguments(["demo.lean", "--backend", "lean"]).backend == "lean"
    for unavailable in ("rocq", "isabelle", "nonsense"):
        with pytest.raises(SystemExit):
            main.parse_arguments(["demo.lean", "--backend", unavailable])


def test_cancellation_releases_backend(tmp_path, monkeypatch):
    source = source_file(tmp_path)
    config = ProofAgentConfig.default()
    config.enable_recording = False
    config.output_dir = str(tmp_path / "output")
    config.log_file = str(tmp_path / "cancel.log")
    backend = StubProverBackend()
    identity = main.TheoremIdentity(
        main.SourceLocation(source, tmp_path), "demo_theorem"
    )
    run(backend.open(identity))

    class ControllerDouble:
        tactic_history = HistoryDouble()

        async def prove_theorem(self, _name):
            await asyncio.Event().wait()

    async def initialize(*_args, **_kwargs):
        return {
            "backend": backend,
            "controller": ControllerDouble(),
            "chat_session": SimpleNamespace(),
        }

    monkeypatch.setattr(main, "initialize_components", initialize)
    monkeypatch.setattr(main, "print_initial_state", lambda *_args: None)
    summary_calls = []
    monkeypatch.setattr(
        main,
        "log_token_statistics",
        lambda components, _logger: summary_calls.append(components),
    )

    async def scenario():
        task = asyncio.create_task(
            main.run_cli(make_args(source), config)
        )
        await asyncio.sleep(0)
        task.cancel()
        with pytest.raises(asyncio.CancelledError):
            await task

    run(scenario())
    assert backend.lifecycle is LifecycleState.CLOSED
    assert summary_calls


class RecordingLogger:
    def __init__(self):
        self.records = []

    def info(self, message, *args):
        self.records.append(message % args if args else message)

    def warning(self, message, *args):
        self.records.append(message % args if args else message)


class StatisticsDouble:
    def get_token_statistics(self):
        return {
            "api_calls": 2,
            "total_prompt_tokens": 120,
            "total_completion_tokens": 30,
            "total_cached_tokens": 40,
            "total_cache_creation_tokens": 10,
            "total_tokens": 150,
            "total_cost_usd": 0.125,
        }


def test_cli_logs_verbose_startup_without_credentials(tmp_path):
    source = source_file(tmp_path)
    args = make_args(source)
    config = ProofAgentConfig.default()
    config.llm.api_key = "must-not-be-logged"
    logger = RecordingLogger()

    main.log_startup_configuration(
        args, config, tmp_path / "output", logger
    )

    output = "\n".join(logger.records)
    assert "Proof Agent Starting" in output
    assert "Backend: lean" in output
    assert f"Full path: {source}" in output
    assert "Model: openai/gpt-4.1" in output
    assert "must-not-be-logged" not in output


def test_cli_logs_detailed_token_and_cost_summary():
    logger = RecordingLogger()

    main.log_token_statistics(
        {"chat_session": StatisticsDouble()}, logger
    )

    output = "\n".join(logger.records)
    assert "API calls: 2" in output
    assert "Prompt tokens: 120" in output
    assert "Completion tokens: 30" in output
    assert "Cached tokens: 40" in output
    assert "Cache-write tokens: 10" in output
    assert "Total tokens: 150" in output
    assert "Estimated cost (USD): $0.1250" in output
    assert "Cache hit rate: 33.3%" in output


def test_backend_name_reaches_the_real_context_manager(tmp_path):
    """main.py must thread the selected backend into ContextManager's prompts.

    Uses the real ContextManager (not ContextDouble) so this exercises the
    exact wiring initialize_components performs, closing the loop on the
    backend-aware prompting fix recorded in handoff.md.
    """
    from agent.context_manager import ContextManager

    source = source_file(tmp_path)
    args = make_args(source)
    config = ProofAgentConfig.default()
    config.enable_recording = False
    backend = StubProverBackend()

    components = run(
        main.initialize_components(
            args, config, SimpleNamespace(info=lambda *_args: None),
            backend_builder=lambda _name, **_options: backend,
            context_manager_factory=ContextManager,
        )
    )
    context_manager = components["controller"].context_manager
    assert context_manager.chat_session.backend_name == "lean"
    assert "Lean" in context_manager.chat_session.messages[0]["content"]

    prompt = context_manager.build_initial_prompt(proof_tree_str="")
    assert "demo_theorem" in prompt
    assert "P /\\ Q -> Q /\\ P" in prompt

    run(main.cleanup_components(
        components, SimpleNamespace(warning=lambda *_args: None)
    ))
