#!/usr/bin/env python3
"""Command-line entry point for the proof agent."""

from __future__ import annotations

import argparse
import asyncio
import logging
import sys
from datetime import datetime
from pathlib import Path
from typing import Any, Callable, Dict, Sequence

sys.path.insert(0, str(Path(__file__).parent))

from agent.context_manager import ContextManager
from agent.interactive_session import InteractiveSessionManager
from agent.proof_controller import ProofController
from backend.lean import discover_theorem_name
from backend.factory import SUPPORTED_BACKENDS, create_backend
from backend.prover_backend import (
    ProverBackend,
    SourceLocation,
    TheoremIdentity,
)
from utils.config import ProofAgentConfig, load_config
from utils.logger import global_logger, setup_logger


def parse_arguments(argv: Sequence[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Automated proof agent using typed prover backends"
    )
    parser.add_argument("proof_file", nargs="?")
    parser.add_argument("--theorem", "-t")
    parser.add_argument("--config", "-c")
    parser.add_argument("--backend", choices=SUPPORTED_BACKENDS)
    parser.add_argument("--plan", "-p")
    parser.add_argument("--max-steps", type=int)
    parser.add_argument(
        "--log-level", choices=["DEBUG", "INFO", "WARNING", "ERROR"]
    )
    parser.add_argument(
        "--library-path",
        action="append",
        nargs=2,
        metavar=("PATH", "NAME"),
    )
    parser.add_argument("--coqproject-option", action="append")
    parser.add_argument(
        "--lean-repl",
        type=Path,
        help="Path to the Lean REPL executable (default: $LEAN_REPL_PATH)",
    )
    parser.add_argument(
        "--lean-project",
        type=Path,
        help="Lake project supplying Lean's search path and Mathlib",
    )
    parser.add_argument("--workspace")
    parser.add_argument("--local-session-caching", action="store_true")
    parser.add_argument("--interactive", "-i", action="store_true")
    parser.add_argument(
        "--save-proof",
        type=Path,
        help="Write the completed proof certificate to this path",
    )
    parser.add_argument(
        "--overwrite",
        action="store_true",
        help="Allow --save-proof to replace an existing file",
    )
    return parser.parse_args(argv)


def validate_arguments(
    args: argparse.Namespace, config: ProofAgentConfig
) -> bool:
    if not args.proof_file:
        args.proof_file = config.coq.proof_file_path
    if not args.proof_file:
        print("Error: no proof file was specified")
        return False
    source = Path(args.proof_file)
    if not source.is_file():
        print(f"Error: proof file not found: {source}")
        return False
    if args.config and not Path(args.config).is_file():
        print(f"Error: configuration file not found: {args.config}")
        return False
    if args.plan and not Path(args.plan).is_file():
        print(f"Error: proof plan not found: {args.plan}")
        return False
    if args.max_steps is not None and args.max_steps <= 0:
        print("Error: --max-steps must be positive")
        return False
    if args.overwrite and args.save_proof is None:
        print("Error: --overwrite requires --save-proof")
        return False
    return True


def _configured_library_paths(
    args: argparse.Namespace, config: ProofAgentConfig
) -> list[dict[str, str]]:
    mappings = [dict(item) for item in config.coq.library_paths]
    for path, name in args.library_path or []:
        mappings.append({"path": path, "name": name})
    return mappings


def _configured_options(
    args: argparse.Namespace, config: ProofAgentConfig
) -> list[str]:
    return [
        *config.coq.coqproject_extra_options,
        *(args.coqproject_option or []),
    ]


def _backend_options(
    args: argparse.Namespace, config: ProofAgentConfig, backend_name: str
) -> dict[str, Any]:
    """Return Lean REPL options."""
    return {
        "repl_path": args.lean_repl or config.lean.repl_path,
        "project_root": args.lean_project or config.lean.project_root,
        "use_lake": config.lean.use_lake,
        "open_timeout": config.lean.open_timeout,
        "max_heartbeats": config.lean.max_heartbeats,
        "automation": config.lean.automation,
    }


def _theorem_name(
    backend_name: str, source: Path, requested: str | None
) -> str:
    if requested:
        return requested
    if backend_name == "lean":
        return discover_theorem_name(source.read_text(encoding="utf-8"))
    raise ValueError(f"--theorem is required for backend {backend_name}")


async def initialize_components(
    args: argparse.Namespace,
    config: ProofAgentConfig,
    logger,
    *,
    backend_builder: Callable[..., ProverBackend] = create_backend,
    context_manager_factory=ContextManager,
) -> Dict[str, Any]:
    """Construct and open all components, closing on partial failure."""
    source = Path(args.proof_file).resolve()
    backend_name = args.backend or config.backend.name
    default_workspace = (
        args.lean_project or config.lean.project_root or source.parent
    )
    workspace = Path(
        args.workspace or config.coq.workspace or default_workspace
    ).resolve()
    backend = backend_builder(
        backend_name,
        timeout=config.coq.timeout,
        library_paths=_configured_library_paths(args, config),
        coqproject_extra_options=_configured_options(args, config),
        workspace=workspace,
        options=_backend_options(args, config, backend_name),
    )
    try:
        theorem_name = _theorem_name(backend_name, source, args.theorem)
        theorem = TheoremIdentity(
            SourceLocation(source, workspace), theorem_name
        )
        initial_state = await backend.open(theorem)
        history_file = Path("data") / "tactic_history.json"
        history_file.parent.mkdir(exist_ok=True)
        proof_plan = (
            Path(args.plan).read_text(encoding="utf-8") if args.plan else None
        )
        context_manager = context_manager_factory(
            backend=backend,
            initial_state=initial_state,
            model=config.llm.model,
            temperature=config.llm.temperature,
            api_key=config.llm.api_key,
            api_base=config.llm.api_base,
            max_tokens=config.llm.max_tokens,
            timeout=config.llm.timeout,
            history_file=str(history_file),
            enable_history_context=config.enable_history_context,
            enable_context_search=config.enable_context_search,
            enable_rollback=config.enable_rollback,
            enable_helper_lemma=config.enable_helper_lemma,
            enable_caching=config.llm.enable_caching,
            proof_plan=proof_plan,
            enable_local_session_caching=args.local_session_caching,
            backend_name=backend_name,
            max_state_chars=config.max_state_chars,
            max_cost_usd=config.llm.max_cost_usd,
        )
        controller = ProofController(
            backend=backend,
            initial_state=initial_state,
            context_manager=context_manager,
            max_steps=config.coq.max_steps,
            max_errors=config.max_errors,
            enable_recording=config.enable_recording,
            enable_error_feedback=config.enable_error_feedback,
            enable_hammer=config.enable_hammer,
            max_context_search=config.max_context_search,
            history_file=str(history_file),
            interactive=config.interactive,
        )
        logger.info(
            "Opened %s with backend %s", theorem_name, backend_name
        )
        return {
            "backend": backend,
            "context_manager": context_manager,
            "chat_session": context_manager.chat_session,
            "controller": controller,
            "initial_state": initial_state,
        }
    except BaseException:
        await backend.close()
        raise


def log_startup_configuration(
    args: argparse.Namespace,
    config: ProofAgentConfig,
    output_directory: Path,
    logger,
) -> None:
    """Log the effective run configuration without exposing credentials."""
    source = Path(args.proof_file).resolve()
    backend_name = args.backend or config.backend.name
    logger.info("=== Proof Agent Starting ===")
    logger.info("Backend: %s", backend_name)
    logger.info("Model: %s", config.llm.model)
    logger.info("Temperature: %s", config.llm.temperature)
    logger.info("LLM response caching: %s", config.llm.enable_caching)
    logger.info(
        "LLM cost ceiling (USD): %s",
        config.llm.max_cost_usd
        if config.llm.max_cost_usd is not None
        else "off",
    )
    logger.info("Proof file: %s", source.name)
    logger.info("Full path: %s", source)
    logger.info("Target theorem: %s", args.theorem or "auto-detect")
    logger.info("Maximum proof steps: %s", config.coq.max_steps)
    logger.info("Maximum rendered state characters: %s", config.max_state_chars)
    logger.info("Context search: %s", config.enable_context_search)
    logger.info("Helper lemmas: %s", config.enable_helper_lemma)
    logger.info("Rollback: %s", config.enable_rollback)
    logger.info("Interactive mode: %s", config.interactive.enabled)
    logger.info("Output directory: %s", output_directory)
    if config.coq.library_paths:
        logger.info("Configured prover libraries:")
        for mapping in config.coq.library_paths:
            logger.info("  %s: %s", mapping["name"], mapping["path"])
    if config.coq.coqproject_extra_options:
        logger.info("Additional _CoqProject options:")
        for option in config.coq.coqproject_extra_options:
            logger.info("  %s", option)


def log_token_statistics(components: Dict[str, Any], logger) -> None:
    """Log cumulative live-model token use and estimated cost."""
    chat_session = components.get("chat_session")
    if chat_session is None:
        context_manager = components.get("context_manager")
        chat_session = getattr(context_manager, "chat_session", None)
    if chat_session is None or not hasattr(chat_session, "get_token_statistics"):
        return
    try:
        statistics = chat_session.get_token_statistics()
        prompt_tokens = int(statistics.get("total_prompt_tokens", 0))
        completion_tokens = int(statistics.get("total_completion_tokens", 0))
        cached_tokens = int(statistics.get("total_cached_tokens", 0))
        cache_creation_tokens = int(
            statistics.get("total_cache_creation_tokens", 0)
        )
        total_tokens = int(
            statistics.get(
                "total_tokens", prompt_tokens + completion_tokens
            )
        )
        logger.info("=== Token Usage Statistics ===")
        logger.info("API calls: %s", statistics.get("api_calls", 0))
        logger.info("Prompt tokens: %s", f"{prompt_tokens:,}")
        logger.info("Completion tokens: %s", f"{completion_tokens:,}")
        logger.info("Cached tokens: %s", f"{cached_tokens:,}")
        logger.info("Cache-write tokens: %s", f"{cache_creation_tokens:,}")
        logger.info("Total tokens: %s", f"{total_tokens:,}")
        logger.info(
            "Estimated cost (USD): $%.4f",
            float(statistics.get("total_cost_usd", 0.0)),
        )
        if prompt_tokens:
            logger.info(
                "Cache hit rate: %.1f%%",
                cached_tokens / prompt_tokens * 100,
            )
        context_manager = components.get("context_manager")
        mitigation_stats = getattr(
            context_manager, "mitigation_statistics", lambda: {}
        )()
        if mitigation_stats:
            logger.info(
                "MITIGATION R1 summary elisions=%d elided_chars=%d "
                "queries_after_elision=%d",
                mitigation_stats.get("state_elisions", 0),
                mitigation_stats.get("state_elided_chars", 0),
                mitigation_stats.get("queries_after_elision", 0),
            )
    except Exception as error:
        logger.warning("Could not retrieve token statistics: %s", error)


def print_initial_state(components: Dict[str, Any], logger) -> None:
    controller = components["controller"]
    logger.info("Initial goals:\n%s", controller.goals() or "(complete)")
    hypotheses = controller.hypotheses()
    if hypotheses:
        logger.info("Initial hypotheses:\n%s", hypotheses)


async def cleanup_components(
    components: Dict[str, Any], logger
) -> None:
    """Save agent history and release backend resources."""
    controller = components.get("controller")
    if controller and controller.tactic_history:
        try:
            controller.tactic_history.save_history()
        except Exception as error:
            logger.warning("Could not save tactic history: %s", error)
    backend = components.get("backend")
    if backend is not None:
        try:
            await backend.close()
        except Exception as error:
            logger.warning("Could not close backend: %s", error)


def _setup_output_directory(
    configured: str | None, source: Path
) -> Path:
    output = (
        Path(configured)
        if configured
        else source.parent
        / f"autorocq-{datetime.now().strftime('%Y%m%d-%H%M%S')}"
    )
    output.mkdir(parents=True, exist_ok=True)
    return output


async def run_cli(
    args: argparse.Namespace,
    config: ProofAgentConfig,
) -> int:
    source = Path(args.proof_file).resolve()
    output_directory = _setup_output_directory(config.output_dir, source)
    config.coq.proof_file_path = str(source)
    config.coq.max_steps = args.max_steps or config.coq.max_steps
    config.log_level = args.log_level or config.log_level
    if args.backend:
        config.backend.name = args.backend
    if args.interactive:
        config.interactive.enabled = True
    if not config.log_file:
        config.log_file = str(output_directory / "autorocq.log")
    global_logger(config.log_level, config.log_file, True)
    logger = setup_logger("Main")
    components: Dict[str, Any] = {}
    exit_code = 1
    log_startup_configuration(args, config, output_directory, logger)
    try:
        components = await initialize_components(args, config, logger)
        print_initial_state(components, logger)
        controller = components["controller"]
        if config.interactive.enabled:
            result = await InteractiveSessionManager(controller).start(
                args.theorem
            )
        else:
            result = await controller.prove_theorem(args.theorem)
        if result and args.save_proof is not None:
            certificate = await controller.save_proof(
                args.save_proof, overwrite=args.overwrite
            )
            logger.info("Saved proof certificate to %s", certificate.destination)
        exit_code = 0 if result else 1
        if result:
            logger.info("Proof completed successfully")
        elif controller.cost_budget_exhausted:
            logger.warning("Cost budget exhausted")
        else:
            logger.warning("Proof incomplete")
        return exit_code
    except asyncio.CancelledError:
        logger.warning("Proof run cancelled")
        raise
    except Exception as error:
        logger.exception("Proof run failed: %s", error)
        return 1
    finally:
        log_token_statistics(components, logger)
        logger.info("Proof file processed: %s", source)
        logger.info("Exit code: %s", exit_code)
        logger.info("=== Proof Agent Finished ===")
        await cleanup_components(components, logger)


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_arguments(argv)
    config = load_config(args.config) if args.config else load_config()
    if not validate_arguments(args, config):
        return 1
    return asyncio.run(run_cli(args, config))


if __name__ == "__main__":
    raise SystemExit(main())
