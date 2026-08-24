"""Context-search reduction and backend transport tests."""

import asyncio
from pathlib import Path

from agent.context_search import ContextSearch, ResultReducer
from tests.stub_backend import StubProverBackend
from backend.prover_backend import SourceLocation, TheoremIdentity


def run(coroutine):
    return asyncio.run(coroutine)


def open_backend(tmp_path: Path):
    source = tmp_path / "demo.stub"
    source.write_text("demo", encoding="utf-8")
    backend = StubProverBackend()
    theorem = TheoremIdentity(
        SourceLocation(source, tmp_path), "demo_theorem"
    )
    run(backend.open(theorem))
    return backend


def test_small_query_result_is_not_reduced():
    reducer = ResultReducer()
    content, method = reducer.reduce_result("and_comm : A /\\ B -> B /\\ A", "check")
    assert method == "none"
    assert content.startswith("and_comm")


def test_large_search_result_is_bounded():
    reducer = ResultReducer()
    content = "\n".join(f"lemma_{index}: True" for index in range(200))
    reduced, method = reducer.reduce_result(content, "direct_search")
    assert method == "structured_summary"
    assert len(reduced) < len(content)
    assert "SEARCH RESULTS SUMMARY" in reduced


def test_native_query_runs_through_backend(tmp_path):
    backend = open_backend(tmp_path)
    result = run(ContextSearch(backend).search("Check and_comm."))
    assert "and_comm" in result.content
    assert result.metadata["query"] == "Check and_comm."
    run(backend.close())


def test_empty_query_has_no_results(tmp_path):
    backend = open_backend(tmp_path)
    result = run(ContextSearch(backend).search(""))
    assert result.result_size > 0
    assert result.relevance_score == 0.0
    run(backend.close())
