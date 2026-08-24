# Lean wired review handoff

## Stack

- Base: `contrib/lean-backend`.
- This branch removes `CoqInterface` and runs the agent, CLI, interactive session, context search, rollback, and proof saving through `ProverBackend` and `LeanReplBackend`.
- The backend factory exposes only `lean`; Rocq and Isabelle remain in their own review stacks.

## Verification

- `PYTHONPATH=proof-search pytest -q -m 'not integration and not live_api' proof-search/tests` — 119 passed, 8 deselected, one pre-existing `PytestReturnNotNoneWarning`.
- `PYTHONPATH=proof-search pytest -q proof-search/tests/test_agent_lean_workflow.py` — 1 passed against the pinned Lean REPL/Lake toolchain, including certificate replay, in 25.32s.
- `rg -n "backend\\.rocq|CoqPytBackend|CoqInterface|coq_interface|backend\\.isabelle" proof-search --glob '*.py'` — no matches.

## Next task

Push `contrib/lean-wired` and open its PR with base `contrib/lean-backend`.
