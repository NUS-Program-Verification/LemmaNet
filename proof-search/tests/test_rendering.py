"""Unit tests for prover-agnostic prompt rendering in agent/rendering.py."""

from pathlib import Path

from agent.rendering import (
    render_context_entry, render_global_context, render_goals,
    render_hypotheses, render_initial_context,
)
from backend.prover_backend import (
    ContextEntry, Goal, GoalId, ProofState, ProvingContext, SourceLocation,
    TheoremIdentity,
)


def theorem(name="demo_theorem") -> TheoremIdentity:
    return TheoremIdentity(SourceLocation(Path("demo.src"), None), name)


def test_render_goals_single_goal_is_bare_conclusion():
    state = ProofState(theorem(), (Goal(GoalId("g0"), "P /\\ Q"),), ProvingContext(), 0)
    assert render_goals(state) == "P /\\ Q"


def test_render_goals_multiple_goals_are_numbered():
    state = ProofState(
        theorem(),
        (Goal(GoalId("g0"), "P"), Goal(GoalId("g1"), "Q")),
        ProvingContext(),
        1,
    )
    assert render_goals(state) == "Goal 1:\nP\n\nGoal 2:\nQ"


def test_render_goals_empty_is_empty_string():
    state = ProofState(theorem(), (), ProvingContext(), 0)
    assert render_goals(state) == ""


def test_render_hypotheses_reads_the_focused_goal():
    hypotheses = (
        ContextEntry("H", "P /\\ Q"),
        ContextEntry("n", "nat", value_text="0"),
    )
    state = ProofState(
        theorem(), (Goal(GoalId("g0"), "Q", hypotheses),), ProvingContext(), 0
    )
    assert render_hypotheses(state) == "H : P /\\ Q\nn := 0 : nat"


def test_render_hypotheses_empty_when_no_goals():
    state = ProofState(theorem(), (), ProvingContext(), 0)
    assert render_hypotheses(state) == ""


def test_render_context_entry_with_and_without_value():
    assert render_context_entry(ContextEntry("H", "P")) == "H : P"
    assert (
        render_context_entry(ContextEntry("x", "nat", value_text="1"))
        == "x := 1 : nat"
    )


def test_render_global_context_caps_and_notes_the_remainder():
    entries = tuple(ContextEntry(f"e{i}", "nat") for i in range(5))
    state = ProofState(
        theorem(), (Goal(GoalId("g0"), "True"),), ProvingContext(entries), 0
    )
    rendered = render_global_context(state, limit=3)
    assert "e0 : nat" in rendered and "e2 : nat" in rendered
    assert "e3 : nat" not in rendered
    assert "and 2 more" in rendered


def test_render_global_context_empty_when_no_entries():
    state = ProofState(theorem(), (Goal(GoalId("g0"), "True"),), ProvingContext(), 0)
    assert render_global_context(state) == ""


def test_render_initial_context_includes_theorem_goal_and_hypotheses():
    hypotheses = (ContextEntry("h", "P /\\ Q"),)
    context = ProvingContext(global_entries=(ContextEntry("and_comm", "..."),))
    state = ProofState(
        theorem("sorted_tail'vc"),
        (Goal(GoalId("g0"), "sorted (drop 1 s)", hypotheses),),
        context,
        0,
    )
    rendered = render_initial_context(state)
    assert "Theorem: sorted_tail'vc" in rendered
    assert "sorted (drop 1 s)" in rendered
    assert "h : P /\\ Q" in rendered
    assert "and_comm : ..." in rendered


def test_render_initial_context_omits_empty_sections():
    state = ProofState(
        theorem(), (Goal(GoalId("g0"), "True"),), ProvingContext(), 0
    )
    rendered = render_initial_context(state)
    assert "Hypotheses:" not in rendered
    assert "Available global declarations:" not in rendered


def test_rendering_caps_each_goal_and_hypothesis_with_explicit_marker():
    events = []
    hypotheses = (
        ContextEntry("huge", "H" * 300),
        ContextEntry("small", "P"),
    )
    state = ProofState(
        theorem(),
        (Goal(GoalId("g0"), "G" * 300, hypotheses),),
        ProvingContext(),
        0,
    )
    goals = render_goals(
        state, max_chars=120, on_elision=lambda kind, count: events.append(
            (kind, count)
        )
    )
    rendered_hypotheses = render_hypotheses(
        state, max_chars=120, on_elision=lambda kind, count: events.append(
            (kind, count)
        )
    )

    assert len(goals) <= 120
    assert "elided" in goals and "use 'query'" in goals
    huge_line, small_line = rendered_hypotheses.splitlines()
    assert len(huge_line) <= 120
    assert "elided" in huge_line and "use 'query'" in huge_line
    assert small_line == "small : P"
    assert [kind for kind, _ in events] == ["goal", "hypothesis"]


def test_rendering_under_the_cap_is_byte_identical():
    state = ProofState(
        theorem(),
        (Goal(GoalId("g0"), "Q", (ContextEntry("h", "P"),)),),
        ProvingContext(),
        0,
    )
    assert render_goals(state, max_chars=12000) == render_goals(state)
    assert render_hypotheses(state, max_chars=12000) == render_hypotheses(state)
    assert render_initial_context(
        state, max_chars=12000
    ) == render_initial_context(state)
