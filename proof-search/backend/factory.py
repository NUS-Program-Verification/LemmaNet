"""Construction and selection of prover backends."""

from __future__ import annotations

from pathlib import Path
from typing import Any, Iterable, Mapping

from .lean import LeanReplBackend
from .prover_backend import ProverBackend


class UnknownBackendError(ValueError):
    """Raised when configuration names an unavailable backend."""


SUPPORTED_BACKENDS = ("lean",)


def create_backend(
    name: str,
    *,
    timeout: int = 10,
    library_paths: Iterable[Mapping[str, str]] = (),
    coqproject_extra_options: Iterable[str] = (),
    workspace: Path | None = None,
    options: Mapping[str, Any] | None = None,
) -> ProverBackend:
    """Create a configured backend without opening a prover session."""
    normalized = name.strip().lower()
    if normalized == "lean":
        selected = options or {}
        repl_path = selected.get("repl_path")
        project_root = selected.get("project_root")
        return LeanReplBackend(
            repl_path=Path(repl_path) if repl_path else None,
            project_root=Path(project_root) if project_root else None,
            timeout=timeout,
            open_timeout=selected.get("open_timeout"),
            max_heartbeats=selected.get("max_heartbeats", 200_000),
            automation=selected.get("automation", "aesop"),
            use_lake=bool(selected.get("use_lake", True)),
        )
    raise UnknownBackendError(
        f"unsupported backend {name!r}; available: {', '.join(SUPPORTED_BACKENDS)}"
    )
