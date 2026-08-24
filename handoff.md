# Isabelle wired review handoff

## Stack

- Base: `contrib/isabelle-backend`.
- This branch removes `CoqInterface` and runs the agent, CLI, interactive session, context search, rollback, and proof saving through `ProverBackend` and `IsabelleBackend`.
- The backend factory exposes only `isabelle`; Rocq and Lean remain in their own review stacks.

## Verification

- `PYTHONPATH=proof-search pytest -q -m 'not integration and not live_api' proof-search/tests` — 116 passed, 8 deselected, one pre-existing `PytestReturnNotNoneWarning`.
- `PYTHONPATH=proof-search pytest -q proof-search/tests/test_agent_isabelle_workflow.py` — 1 passed against Isabelle2025-2/Isabelle-MCP, including certificate replay, in 58.28s.
- `rg -n "backend\\.rocq|CoqPytBackend|CoqInterface|coq_interface|backend\\.lean" proof-search --glob '*.py'` — no matches.

## Next task

Review the narrow fork stack [#1](https://github.com/dingf3ng/LemmaNet/pull/1) → [#4](https://github.com/dingf3ng/LemmaNet/pull/4) → [#7](https://github.com/dingf3ng/LemmaNet/pull/7). The corresponding upstream sequence is [#3](https://github.com/NUS-Program-Verification/LemmaNet/pull/3) → [#6](https://github.com/NUS-Program-Verification/LemmaNet/pull/6) → draft [#9](https://github.com/NUS-Program-Verification/LemmaNet/pull/9).

After upstream #6 merges, rebase this branch onto the updated upstream `main`, push with `--force-with-lease`, and mark #9 ready for review.
