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

Review the narrow fork stack [#1](https://github.com/dingf3ng/LemmaNet/pull/1) → [#2](https://github.com/dingf3ng/LemmaNet/pull/2) → [#5](https://github.com/dingf3ng/LemmaNet/pull/5). The corresponding upstream sequence is [#3](https://github.com/NUS-Program-Verification/LemmaNet/pull/3) → [#4](https://github.com/NUS-Program-Verification/LemmaNet/pull/4) → draft [#7](https://github.com/NUS-Program-Verification/LemmaNet/pull/7).

After upstream #4 merges, rebase this branch onto the updated upstream `main`, push with `--force-with-lease`, and mark #7 ready for review.
