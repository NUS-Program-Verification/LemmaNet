"""Structured context-query entry tests."""

from agent.context_search import ResultReducer


def test_search_entries_keep_names_modules_and_signatures():
    reducer = ResultReducer()
    entries = reducer._parse_search_entries(
        [
            "Coq.Lists.List.app_nil_r: forall A (xs : list A), xs ++ nil = xs",
            "Nat.add_comm: forall n m, n + m = m + n",
        ]
    )
    assert entries[0]["module"] == "Coq.Lists.List"
    assert entries[0]["name"] == "app_nil_r"
    assert entries[1]["name"] == "add_comm"


def test_goal_keywords_rank_matching_entry_first():
    reducer = ResultReducer()
    entries = [
        {"name": "mul_zero", "signature": "n * 0 = 0", "module": "Nat"},
        {"name": "add_comm", "signature": "n + m = m + n", "module": "Nat"},
    ]
    ranked = reducer._rank_entries(entries, "addition add operation")
    assert ranked[0]["name"] == "add_comm"
