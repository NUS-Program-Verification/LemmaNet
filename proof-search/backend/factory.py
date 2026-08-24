"""Construction and selection of prover backends."""

from __future__ import annotations

from pathlib import Path
from typing import Any, Iterable, Mapping

from .isabelle import IsabelleBackend
from .prover_backend import ProverBackend


class UnknownBackendError(ValueError):
    """Raised when configuration names an unavailable backend."""


SUPPORTED_BACKENDS = ("isabelle",)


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
    if normalized == "isabelle":
        selected = options or {}
        return IsabelleBackend(
            logic=selected.get("logic") or "HOL",
            session_dirs=selected.get("session_dirs") or (),
            timeout=timeout,
            automation=selected.get("automation", "apply auto"),
        )
    raise UnknownBackendError(
        f"unsupported backend {name!r}; available: {', '.join(SUPPORTED_BACKENDS)}"
    )
