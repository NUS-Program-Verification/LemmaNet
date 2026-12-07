import json
import re
import subprocess
import sys
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(PROJECT_ROOT))
sys.path.insert(0, str(PROJECT_ROOT.parent / "proof-search"))
sys.path.insert(0, str(PROJECT_ROOT.parent / "scripts"))

import run

VC = """From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Fixpoint sumn (n : nat) : nat := match n with 0%nat => 0%nat | S m => (n + sumn m)%nat end.
Theorem goal : (2 * sumn 3 = 3 * 4)%nat.
Proof.
Admitted.
"""

OFFLINE_LEMMAS = [
    # Offline discovery admits both lemmas; online proof search proves only gauss.
    {"step": "STEP 1", "names": ["gauss"], "status": "admitted",
     "text": "Lemma gauss : forall n, (2 * sumn n = n * (n + 1))%nat.\nProof. Admitted.",
     "original": "Lemma gauss : forall n, (2 * sumn n = n * (n + 1))%nat. Proof. reflexivity. Qed."},
    {"step": "STEP 1", "names": ["hard"], "status": "admitted",
     "text": "Lemma hard : forall n, (sumn n <= n * n)%nat.\nProof. Admitted.",
     "original": "Lemma hard : forall n, (sumn n <= n * n)%nat. Proof. reflexivity. Qed."},
    # Later helpers use both lemmas; Parameter declarations are rejected.
    {"step": "STEP 2", "names": ["use_gauss"], "status": "proved",
     "text": "Lemma use_gauss : (2 * sumn 3 = 3 * 4)%nat. Proof. apply gauss. Qed."},
    {"step": "STEP 2", "names": ["use_hard"], "status": "proved",
     "text": "Lemma use_hard : (sumn 2 <= 2 * 2)%nat. Proof. apply hard. Qed."},
    {"step": "STEP 2", "names": [], "status": "proved", "text": "Parameter sumn' : nat -> nat."},
]

GAUSS_PROOF = """Proof.
  induction n as [|n IH]; [reflexivity|].
  change (sumn (S n)) with (S n + sumn n)%nat. nia.
Qed."""


@pytest.fixture
def workdir(tmp_path, monkeypatch):
    monkeypatch.setattr(run, "WORK_DIR", tmp_path)
    vc = tmp_path / "vc.v"
    vc.write_text(VC)
    lemmas_file = tmp_path / "offline_lemmas.json"
    lemmas_file.write_text(json.dumps({"vc": str(vc), "target": "goal", "declarations": OFFLINE_LEMMAS}))
    config = tmp_path / "config.json"
    config.write_text(json.dumps({"coq": {"library_paths": []}}))
    return tmp_path, vc, lemmas_file, config


def fake_agent(proofs):
    """Build a stub that inserts a supplied proof for the VC's final lemma.

    Return failure when no proof is available.
    """
    calls = []

    def run_proof_search(idx, vc_file, plan_file, config, compile_only=False, output_dir=None):
        text = vc_file.read_text()
        name = re.findall(r"Lemma (\w+)", text)[-1]
        calls.append(name)
        if name not in proofs:
            return 1
        at = text.rindex("Proof. Admitted.")
        output_dir.mkdir(parents=True, exist_ok=True)
        (output_dir / vc_file.name).write_text(text[:at] + proofs[name] + text[at + len("Proof. Admitted."):])
        return 0

    return run_proof_search, calls


def test_compile_only_inserts_lemmas_and_keeps_unproved_ones_admitted(workdir):
    tmp_path, vc, lemmas_file, config = workdir
    run.merge_offline_lemmas(vc, lemmas_file, config, 1, online=False)
    merged = vc.read_text()
    assert "Parameter sumn'" not in merged
    assert merged.index("Lemma gauss") < merged.index("Lemma use_gauss") < merged.index("Theorem goal")
    assert "Lemma hard : forall n, (sumn n <= n * n)%nat.\nProof. Admitted." in merged
    assert run.compile_coq_file(vc, config)[0]


def test_admitted_lemmas_are_proved_first_and_failures_remove_their_users(workdir, monkeypatch):
    tmp_path, vc, lemmas_file, config = workdir
    run_proof_search, calls = fake_agent({"gauss": GAUSS_PROOF})
    monkeypatch.setattr(run, "run_proof_search", run_proof_search)

    run.merge_offline_lemmas(vc, lemmas_file, config, 1, online=True)
    merged = vc.read_text()

    assert calls == ["gauss", "hard"]
    assert "change (sumn (S n))" in merged
    assert "Lemma hard" not in merged and "use_hard" not in merged
    assert merged.index("Lemma gauss") < merged.index("Lemma use_gauss") < merged.index("Theorem goal")
    # The only unproven theorem left is the target.
    assert merged.count("Admitted.") == 1
    assert run.compile_coq_file(vc, config) == (True, "")


def test_compile_only_uses_the_coqproject_the_online_agent_writes(tmp_path):
    # Resolve relative paths from the VC directory and forward extra options to Rocq.
    lib = tmp_path / "lib"
    lib.mkdir()
    (lib / "Defs.v").write_text("Definition lib_one : nat := 1.\n")
    subprocess.run(["coqc", "-R", ".", "L", "Defs.v"], cwd=lib, check=True, capture_output=True)
    config = tmp_path / "config.json"
    config.write_text(json.dumps({"coq": {"library_paths": [{"path": "lib", "name": "L"}],
                                          "coqproject_extra_options": ["-arg -impredicative-set"]}}))
    vc = tmp_path / "vc.v"
    vc.write_text("From L Require Import Defs.\nDefinition impredicative : Set := forall A : Set, A -> A.\n"
                  "Theorem goal : lib_one = 1. Proof. reflexivity. Qed.\n")
    assert run.compile_coq_file(vc, config) == (True, "")
    vc.write_text(vc.read_text() + "Lemma broken : lib_one = 2. Proof. reflexivity. Qed.\n")
    ok, error = run.compile_coq_file(vc, config)
    assert not ok and error
