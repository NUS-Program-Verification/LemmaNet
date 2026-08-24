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

Push `contrib/isabelle-wired` and open its PR with base `contrib/isabelle-backend`.
