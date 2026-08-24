# Rocq wired review handoff

## Stack

- Base: `contrib/rocq-backend`.
- This branch removes `CoqInterface` and runs the agent, CLI, interactive session, context search, rollback, and proof saving through `ProverBackend` and `CoqPytBackend`.
- The backend factory exposes only `rocq`; Lean and Isabelle remain in their own review stacks.

## Verification

- `PYTHONPATH=proof-search pytest -q -m 'not integration and not live_api' proof-search/tests` — 92 passed, 37 deselected, one pre-existing `PytestReturnNotNoneWarning`.
- `PYTHONPATH=proof-search pytest -q proof-search/tests/test_agent_rocq_workflow.py` — 1 passed against the installed Rocq/coq-lsp toolchain in 7.27s.
- `rg -n "backend\\.coq_interface|CoqInterface|coq_interface" proof-search --glob '*.py'` — no matches.

## Next task

Push `contrib/rocq-wired` and open its PR with base `contrib/rocq-backend`.
