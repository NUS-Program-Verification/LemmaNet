"""Construction and selection of prover backends."""

from __future__ import annotations

from pathlib import Path
from typing import Iterable, Mapping

from .rocq import CoqLibraryPath, CoqPytBackend
from .prover_backend import ProverBackend


class UnknownBackendError(ValueError):
    """Raised when configuration names an unavailable backend."""


SUPPORTED_BACKENDS = ("rocq",)


def _rocq_backend(
    *,
    timeout: int,
    library_paths: Iterable[Mapping[str, str]],
    coqproject_extra_options: Iterable[str],
    workspace: Path | None,
    options: Mapping[str, object],
) -> ProverBackend:
    base = workspace.resolve() if workspace is not None else Path.cwd()
    mappings = []
    for item in library_paths:
        path = Path(item["path"])
        if not path.is_absolute():
            path = base / path
        mappings.append(CoqLibraryPath(path.resolve(), item["name"]))
    return CoqPytBackend(
        timeout=timeout,
        library_paths=mappings,
        coqproject_extra_options=coqproject_extra_options,
        index_imported_libraries=bool(
            options.get("index_imported_libraries", True)
        ),
    )


def create_backend(
    name: str,
    *,
    timeout: int = 10,
    library_paths: Iterable[Mapping[str, str]] = (),
    coqproject_extra_options: Iterable[str] = (),
    workspace: Path | None = None,
    options: Mapping[str, object] | None = None,
) -> ProverBackend:
    """Create a configured backend without opening a prover session."""
    normalized = name.strip().lower()
    if normalized == "rocq":
        return _rocq_backend(
            timeout=timeout,
            library_paths=library_paths,
            coqproject_extra_options=coqproject_extra_options,
            workspace=workspace,
            options=options or {},
        )
    raise UnknownBackendError(
        f"unsupported backend {name!r}; available: {', '.join(SUPPORTED_BACKENDS)}"
    )
