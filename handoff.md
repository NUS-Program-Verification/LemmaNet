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

Review the narrow fork stack [#1](https://github.com/dingf3ng/LemmaNet/pull/1) → [#3](https://github.com/dingf3ng/LemmaNet/pull/3) → [#6](https://github.com/dingf3ng/LemmaNet/pull/6). The corresponding upstream sequence is [#3](https://github.com/NUS-Program-Verification/LemmaNet/pull/3) → [#5](https://github.com/NUS-Program-Verification/LemmaNet/pull/5) → draft [#8](https://github.com/NUS-Program-Verification/LemmaNet/pull/8).

After upstream #5 merges, rebase this branch onto the updated upstream `main`, push with `--force-with-lease`, and mark #8 ready for review.
