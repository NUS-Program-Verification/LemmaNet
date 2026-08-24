"""Backend-aware prompting: system prompt, tool schemas, and the initial prompt.

Covers the live-run gap recorded in handoff.md's 2026-08-17 decisions: prompts
and tool descriptions were hardcoded to Coq regardless of the selected
backend, and the initial prompt was built by re-parsing the source file with a
Rocq-only extractor, so Lean and Isabelle runs saw "(current theorem not
found)". These tests are deterministic and make no model requests.
"""

import asyncio
from pathlib import Path
from types import SimpleNamespace

import pytest

from agent.context_manager import (
    BACKEND_PROMPT_PROFILES, ContextManager, CoqChatSession, backend_prompt_profile,
)
from backend.prover_backend import (
    ContextEntry, Goal, GoalId, ProofState, ProvingContext, SourceLocation,
    TheoremIdentity,
)
from tests.stub_backend import StubProverBackend


def tool(session: CoqChatSession, name: str) -> dict:
    return next(t for t in session.tools if t["function"]["name"] == name)


def command_description(session: CoqChatSession, name: str) -> str:
    """The nested description shown for a tool's `command` argument."""
    return tool(session, name)["function"]["parameters"]["properties"]["command"]["description"]


@pytest.mark.parametrize("backend_name", ["rocq", "lean", "isabelle"])
def test_every_backend_has_a_distinct_profile(backend_name):
    profile = backend_prompt_profile(backend_name)
    assert profile.display_name
    assert profile.tactic_examples
    assert profile.query_help
    assert profile.unsound_examples
    assert profile.helper_lemma_native


def test_chat_session_stops_before_calling_model_at_cost_ceiling(monkeypatch):
    session = CoqChatSession(
        max_cost_usd=1.0, enable_local_session_caching=False
    )
    session.total_cost = 1.01

    def unexpected_call(**_kwargs):
        raise AssertionError("model call crossed the configured cost ceiling")

    monkeypatch.setattr("agent.context_manager.litellm.completion", unexpected_call)
    result = session.send_message("continue")

    assert result["error"] == "cost budget exhausted"
    assert session.cost_budget_exhausted


def test_chat_session_logs_usage_for_each_live_model_call(monkeypatch):
    session = CoqChatSession(
        reasoning_effort="none", enable_local_session_caching=False
    )
    usage_logs = []
    captured = {}
    response = SimpleNamespace(
        choices=[SimpleNamespace(message=SimpleNamespace(
            content=None,
            tool_calls=[SimpleNamespace(
                id="call-1",
                function=SimpleNamespace(name="plan", arguments='{"plan": "p"}'),
            )],
        ))],
        usage=SimpleNamespace(
            prompt_tokens=123,
            completion_tokens=17,
            prompt_tokens_details=SimpleNamespace(cached_tokens=23),
        ),
    )
    def completion(**kwargs):
        captured.update(kwargs)
        return response

    monkeypatch.setattr("agent.context_manager.litellm.completion", completion)
    monkeypatch.setattr("agent.context_manager.litellm.completion_cost", lambda **_: 0.0123)
    monkeypatch.setattr(session.logger, "info", lambda message, *args: usage_logs.append(message % args))

    result = session.send_message("continue")

    assert result["prompt_tokens"] == 123
    assert captured["reasoning_effort"] == "none"
    assert usage_logs == [
        "LLM_USAGE call=1 prompt_tokens=123 completion_tokens=17 "
        "cached_tokens=23 cost_usd=0.0123 cumulative_cost_usd=0.0123"
    ]


def test_profiles_are_actually_different_across_backends():
    names = {profile.display_name for profile in BACKEND_PROMPT_PROFILES.values()}
    assert len(names) == len(BACKEND_PROMPT_PROFILES)


def test_unknown_backend_name_falls_back_to_rocq_rather_than_raising():
    assert backend_prompt_profile("nonexistent") is backend_prompt_profile("rocq")


@pytest.mark.parametrize("backend_name, expected, forbidden", [
    ("rocq", "Coq (8.18.0)", ("Lean", "Isabelle")),
    ("lean", "Lean 4 (4.21.0)", ("Coq", "Isabelle")),
    ("isabelle", "Isabelle/HOL (Isabelle2025-2)", ("Coq", "Lean 4")),
])
def test_system_prompt_and_tool_descriptions_name_the_right_prover(
    backend_name, expected, forbidden
):
    session = CoqChatSession(backend_name=backend_name, enable_local_session_caching=False)
    system_prompt = session.messages[0]["content"]
    tactic_description = tool(session, "tactic")["function"]["description"]
    query_description = tool(session, "query")["function"]["description"]

    for text in (system_prompt, tactic_description, query_description):
        assert expected in text
        for other in forbidden:
            assert other not in text


def test_query_tool_offers_the_prover_native_syntax():
    lean_query = command_description(
        CoqChatSession(backend_name="lean", enable_local_session_caching=False),
        "query",
    )
    assert "#find" in lean_query and "#check" in lean_query
    assert "Search [identifier]" not in lean_query

    isabelle_query = command_description(
        CoqChatSession(backend_name="isabelle", enable_local_session_caching=False),
        "query",
    )
    assert "find_theorems" in isabelle_query and "thm" in isabelle_query
    assert "Search [identifier]" not in isabelle_query


def test_lean_profile_steers_away_from_open_ended_find():
    description = command_description(
        CoqChatSession(backend_name="lean", enable_local_session_caching=False),
        "query",
    )
    assert "Prefer exact?, apply?, and #check" in description
    assert "open-ended #find" in description
    assert "may be rejected" in description


def test_helper_lemma_tool_names_the_native_construct():
    lean_tool = tool(
        CoqChatSession(backend_name="lean", enable_local_session_caching=False),
        "helper_lemma",
    )
    assert "have" in lean_tool["function"]["description"]

    isabelle_tool = tool(
        CoqChatSession(backend_name="isabelle", enable_local_session_caching=False),
        "helper_lemma",
    )
    assert "subgoal_tac" in isabelle_tool["function"]["description"]


def test_defaulting_to_rocq_reproduces_the_original_prompt_text():
    """Every existing caller that omits backend_name must see unchanged output."""
    default_session = CoqChatSession(enable_local_session_caching=False)
    rocq_session = CoqChatSession(backend_name="rocq", enable_local_session_caching=False)
    assert default_session.messages[0]["content"] == rocq_session.messages[0]["content"]


@pytest.fixture
def initial_state() -> ProofState:
    theorem = TheoremIdentity(
        SourceLocation(Path("demo_theorem.src"), None), "demo_theorem"
    )
    hypotheses = (ContextEntry("h", "P /\\ Q"),)
    return ProofState(
        theorem, (Goal(GoalId("g0"), "Q /\\ P", hypotheses),), ProvingContext(), 0
    )


def test_initial_prompt_renders_the_typed_goal_not_the_source_file(
    tmp_path: Path, initial_state
):
    """Reproduces the live-run failure deterministically.

    The source file holds text no Rocq-syntax extractor can parse (it could
    just as well be a Lean or Isabelle obligation); the fixed
    `build_initial_prompt` must still render the real goal because it reads
    the typed `ProofState`, never the file.
    """
    source = tmp_path / "demo_theorem.src"
    source.write_text("this is not Rocq syntax at all\n", encoding="utf-8")
    theorem = TheoremIdentity(SourceLocation(source, tmp_path), "demo_theorem")
    state = ProofState(
        theorem, initial_state.goals, initial_state.context, initial_state.revision
    )

    manager = ContextManager(
        backend=StubProverBackend(),
        initial_state=state,
        backend_name="lean",
        enable_caching=False,
    )
    prompt = manager.build_initial_prompt(proof_tree_str="")

    assert "Q /\\ P" in prompt
    assert "h : P /\\ Q" in prompt
    assert "demo_theorem" in prompt
    assert "not found" not in prompt
    assert "this is not Rocq syntax" not in prompt


def test_context_manager_threads_backend_name_to_the_chat_session(initial_state):
    manager = ContextManager(
        backend=StubProverBackend(),
        initial_state=initial_state,
        backend_name="isabelle",
        enable_caching=False,
    )
    assert manager.chat_session.backend_name == "isabelle"
    assert "Isabelle" in manager.chat_session.messages[0]["content"]


def test_context_manager_defaults_to_rocq_when_backend_name_is_omitted(initial_state):
    manager = ContextManager(
        backend=StubProverBackend(), initial_state=initial_state, enable_caching=False,
    )
    assert manager.chat_session.backend_name == "rocq"


def test_context_manager_records_elisions_and_following_queries(
    tmp_path, caplog
):
    theorem = TheoremIdentity(
        SourceLocation(tmp_path / "huge.v", tmp_path), "huge"
    )
    state = ProofState(
        theorem,
        (
            Goal(
                GoalId("g0"),
                "G" * 400,
                (ContextEntry("huge", "H" * 400),),
            ),
        ),
        ProvingContext(),
        0,
    )
    manager = ContextManager(
        backend=StubProverBackend(),
        initial_state=state,
        enable_caching=False,
        max_state_chars=120,
        history_file=str(tmp_path / "history.json"),
    )

    with caplog.at_level("INFO"):
        prompt = manager.build_initial_prompt("")
    assert prompt.count("use 'query' for details") == 2
    assert manager.mitigation_statistics()["state_elisions"] == 2

    async def search(_query):
        return "result", True

    manager._execute_context_search = search
    asyncio.run(manager.handle_query_call("Search x", "tool-1"))
    stats = manager.mitigation_statistics()
    assert stats["queries_after_elision"] == 1
