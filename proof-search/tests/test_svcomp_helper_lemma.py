import pytest
pytestmark = pytest.mark.integration

import sys
import os
from pathlib import Path

# Add project root to path
PROJECT_ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(PROJECT_ROOT))

from backend.rocq.session import CoqPytSession


TEST_CONTENT = """Definition is_sint32 (x : nat) : Prop :=
  x = x.

Lemma main :
  forall i : nat, is_sint32 i.
Proof.
Admitted.
"""


def print_current_goals(coqpyt_session):
    """Print current goals from the CoqPytSession."""
    print("\nCurrent Goals:")
    try:
        goals_str = coqpyt_session.get_goal_str()
        if goals_str and goals_str != "No current goals":
            print(goals_str)
        else:
            print("(No goals remaining)")
    except Exception as e:
        print(f"(Error getting goals: {e})")


def print_current_hypotheses(coqpyt_session):
    """Print current hypotheses from the CoqPytSession."""
    print("\nCurrent Hypotheses:")
    try:
        hypotheses_str = coqpyt_session.get_hypothesis()
        if hypotheses_str and hypotheses_str.strip():
            print(hypotheses_str)
        else:
            print("(No hypotheses)")
    except Exception as e:
        print(f"(Error getting hypotheses: {e})")


def print_current_proof_state(coqpyt_session):
    """Print complete current proof state."""
    print("\n" + "CURRENT PROOF STATE".center(80, "="))
    print_current_hypotheses(coqpyt_session)
    print_current_goals(coqpyt_session)
    print("=" * 80)


def test_helper_lemma_completion_closes_subproof(tmp_path):
    """Test CoqPytSession helper-lemma brace completion on an SV-COMP-style goal."""
    coq_file = tmp_path / "svcomp_helper_lemma.v"
    coq_file.write_text(TEST_CONTENT, encoding="utf-8")
    old_home = os.environ.get("HOME")
    os.environ["HOME"] = str(tmp_path)

    coqpyt_session = CoqPytSession(
        file_path=str(coq_file),
        workspace=str(tmp_path),
        timeout=20,
    )

    try:
        print(f"Loading file: {coq_file}")
        assert coqpyt_session.load(), coqpyt_session.get_last_error()

        tactics = [
            "intros i.",
            "assert (Hhelper: forall x : nat, is_sint32 x).",
            "{",
        ]

        for i, tactic in enumerate(tactics, 1):
            print(f"\nStep {i}: Applying tactic: {tactic}")
            assert coqpyt_session.apply_tactic(tactic), coqpyt_session.get_last_error()
            print_current_proof_state(coqpyt_session)

        assert not coqpyt_session.is_helper_lemma_proof_complete()

        print("\nSolving helper lemma sub-proof")
        helper_tactics = [
            "intros x.",
            "unfold is_sint32.",
            "reflexivity.",
        ]

        for tactic in helper_tactics:
            assert coqpyt_session.apply_tactic(tactic), coqpyt_session.get_last_error()

        print_current_proof_state(coqpyt_session)

        assert coqpyt_session.is_helper_lemma_proof_complete()
        assert coqpyt_session.proof.steps[-1].text.strip() == "}"

        print("\nSolving main proof with helper lemma in context")
        assert coqpyt_session.apply_tactic("apply Hhelper."), coqpyt_session.get_last_error()

        status = coqpyt_session.get_proof_completion_status()
        assert status["is_complete"], status
        assert status["qed_already_applied"], status

    finally:
        coqpyt_session.close()
        if old_home is None:
            os.environ.pop("HOME", None)
        else:
            os.environ["HOME"] = old_home


if __name__ == "__main__":
    import tempfile

    with tempfile.TemporaryDirectory() as tmp_dir:
        test_helper_lemma_completion_closes_subproof(Path(tmp_dir))
