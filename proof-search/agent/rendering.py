"""Prover-agnostic rendering of typed proof state for prompts and the UI.

Shared by `context_manager.py` and `proof_controller.py`. It exists as its own
module because `proof_controller.py` imports `ContextManager`, so the renderers
cannot live in either file without a circular import.
"""

from __future__ import annotations

from typing import Callable

from backend.prover_backend import ContextEntry, ProofState

ElisionCallback = Callable[[str, int], None]

# Keeps the initial prompt bounded on NTP4VC obligations, which can carry many
# generated global declarations. The agent's `query` tool is the paper-intended
# way to look up anything not shown here.
_MAX_GLOBAL_ENTRIES = 20


def _cap_text(
    text: str,
    *,
    max_chars: int | None,
    kind: str,
    on_elision: ElisionCallback | None,
) -> str:
    if max_chars is None or len(text) <= max_chars:
        return text
    marker = "... [elided; use 'query' for details]"
    prefix_length = max(0, max_chars - len(marker))
    while True:
        elided = len(text) - prefix_length
        marker = (
            f"... [elided {elided} characters; use 'query' for details]"
        )
        adjusted = max(0, max_chars - len(marker))
        if adjusted == prefix_length:
            break
        prefix_length = adjusted
    if on_elision is not None:
        on_elision(kind, len(text) - prefix_length)
    if len(marker) > max_chars:
        return marker[:max_chars]
    return text[:prefix_length] + marker


def render_goals(
    state: ProofState,
    *,
    max_chars: int | None = None,
    on_elision: ElisionCallback | None = None,
) -> str:
    """Render typed goals for prompts and the existing proof-tree UI."""
    if not state.goals:
        return ""
    conclusions = [
        _cap_text(
            goal.conclusion,
            max_chars=max_chars,
            kind="goal",
            on_elision=on_elision,
        )
        for goal in state.goals
    ]
    if len(conclusions) == 1:
        return conclusions[0]
    return "\n\n".join(
        f"Goal {index + 1}:\n{conclusion}"
        for index, conclusion in enumerate(conclusions)
    )


def render_hypotheses(
    state: ProofState,
    *,
    max_chars: int | None = None,
    on_elision: ElisionCallback | None = None,
) -> str:
    """Render hypotheses for the focused goal."""
    if not state.goals:
        return ""
    return "\n".join(
        render_context_entry(
            entry,
            max_chars=max_chars,
            kind="hypothesis",
            on_elision=on_elision,
        )
        for entry in state.goals[0].hypotheses
    )


def render_context_entry(
    entry: ContextEntry,
    *,
    max_chars: int | None = None,
    kind: str = "context",
    on_elision: ElisionCallback | None = None,
) -> str:
    if entry.value_text is None:
        rendered = f"{entry.name} : {entry.type_text}"
    else:
        rendered = f"{entry.name} := {entry.value_text} : {entry.type_text}"
    return _cap_text(
        rendered,
        max_chars=max_chars,
        kind=kind,
        on_elision=on_elision,
    )


def render_global_context(
    state: ProofState,
    *,
    limit: int = _MAX_GLOBAL_ENTRIES,
    max_chars: int | None = None,
    on_elision: ElisionCallback | None = None,
) -> str:
    """Render a capped slice of the global declarations `open` reported."""
    entries = state.context.global_entries
    if not entries:
        return ""
    shown = entries[:limit]
    rendered = "\n".join(
        render_context_entry(
            entry,
            max_chars=max_chars,
            kind="global",
            on_elision=on_elision,
        )
        for entry in shown
    )
    remaining = len(entries) - len(shown)
    if remaining > 0:
        rendered += (
            f"\n... and {remaining} more; use 'query' to look up a specific one."
        )
    return rendered


def render_initial_context(
    state: ProofState,
    *,
    max_chars: int | None = None,
    on_elision: ElisionCallback | None = None,
) -> str:
    """Render the theorem, goal, hypotheses, and global context for the initial prompt.

    Built entirely from the typed `ProofState` every backend returns, so it
    needs no prover-specific source parsing. The agent's `query` tool covers
    anything not surfaced here, matching the paper's context-awareness design:
    the agent decides what more it needs rather than receiving everything
    upfront.
    """
    lines = [
        f"Theorem: {state.theorem.name}",
        "",
        "Goal:",
        render_goals(
            state, max_chars=max_chars, on_elision=on_elision
        ),
    ]
    hypotheses = render_hypotheses(
        state, max_chars=max_chars, on_elision=on_elision
    )
    if hypotheses:
        lines += ["", "Hypotheses:", hypotheses]
    global_context = render_global_context(
        state, max_chars=max_chars, on_elision=on_elision
    )
    if global_context:
        lines += ["", "Available global declarations:", global_context]
    return "\n".join(lines)
