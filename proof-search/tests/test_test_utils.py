"""Tests for helpers that temporarily rewrite prover fixtures."""

from tests.test_utils import (
    reset_coq_file_to_admitted,
    restore_coq_file_from_backup,
)


def test_reset_inline_coq_proof_and_restore_exact_source(tmp_path):
    source = tmp_path / "Inline.v"
    original = (
        "Lemma first : True.\n"
        "Proof. exact I. Qed.\n"
        "Lemma second : True.\n"
        "Proof. exact I. Qed.\n"
    )
    source.write_text(original, encoding="utf-8")

    assert reset_coq_file_to_admitted(source, backup=True)
    assert source.read_text(encoding="utf-8") == (
        "Lemma first : True.\n"
        "Proof.\n"
        "Admitted.\n"
        "Lemma second : True.\n"
        "Proof. exact I. Qed.\n"
    )

    assert restore_coq_file_from_backup(source)
    assert source.read_text(encoding="utf-8") == original
