import subprocess
import sys
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).parent.parent
sys.path.insert(0, str(PROJECT_ROOT))
sys.path.insert(0, str(PROJECT_ROOT.parent / "proof-search"))

from lemma_checker import ADMITTED, PROVED, PROVED_BY_AUTO, LemmaChecker

VC = """From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Definition is_sint32 (x : Z) : Prop := -2147483648 <= x < 2147483648.
Definition framed (m : Z -> Z) : Prop := forall p, m p <= 0.
Theorem goal : forall x, is_sint32 x -> is_sint32 (x - 1) \\/ x = -2147483648.
Proof.
Admitted.
"""


@pytest.fixture
def vc(tmp_path):
    path = tmp_path / "vc.v"
    path.write_text(VC)
    return path


@pytest.fixture
def env(vc):
    with LemmaChecker(vc, library_paths=[]) as environment:
        yield environment


def statuses(report):
    return {(u.names[0] if u.names else u.original.split()[0]): u.status for u in report.results}


def test_environment_stops_before_the_target(env):
    assert env.target_name == "goal"
    assert env.environment.rstrip().endswith("forall p, m p <= 0.")
    assert env.target_statement.startswith("Theorem goal :")


def test_the_target_is_the_proof_the_online_agent_picks(tmp_path):
    from tests.test_utils import create_proof_file

    path = tmp_path / "two.v"
    path.write_text("Lemma done : True. Proof. exact I. Qed.\n"
                    "Lemma todo : 1 = 1. Proof. Admitted.\n"
                    "Lemma later : True. Proof. exact I. Qed.\n")
    with LemmaChecker(path, library_paths=[]) as env:
        assert env.target_name == "todo"
        assert env.environment.strip() == "Lemma done : True. Proof. exact I. Qed."
    proof_file = create_proof_file(path, workspace=str(tmp_path))
    try:
        assert proof_file.unproven_proofs[0].text.startswith("Lemma todo")
    finally:
        proof_file.close()


def test_assumptions_imports_options_and_admitted_are_rejected(env):
    report = env.check("""
Parameter framed : (Z -> Z) -> Prop.
Axiom ax : False.
From Stdlib Require Import List.
Open Scope nat_scope.
Notation "'zz'" := 0.
Lemma adm : True. Proof. Admitted.
Lemma open : True. Proof. exact I.
""")
    assert [u.status for u in report.results] == ["rejected"] * 7
    assert not report.accepted


ALLOWED = {
    "d1": "Definition d1 (x : Z) : Z := x + 1.",
    "f1": "Fixpoint f1 (n : nat) : nat := match n with 0%nat => 0%nat | S m => f1 m end.",
    "i1": "Inductive i1 : Type := c1 | c2.",
    "r1": "Record r1 := { fld1 : Z }.",
    "t1": "Theorem t1 : True. Proof. exact I. Qed.",
    "co1": "Corollary co1 : True. Proof. exact I. Qed.",
    "fa1": "Fact fa1 : True. Proof. exact I. Qed.",
    "ex1": "Example ex1 : True. Proof. exact I. Qed.",
    "pd1": "Definition pd1 : Z. Proof. exact 0. Defined.",
    "hr1": "#[export] Hint Resolve t1 : core.",
    "hw1": "Lemma hw1 : forall x : Z, x + 0 = x. Proof. intros; lia. Qed.\n#[export] Hint Rewrite hw1 : lemmanet.",
    "lt1": "Ltac lt1 := intros; lia.",
}

REJECTED = [
    "Conjecture cj : True.", "Hypothesis hy : True.", "Variable va : Z.", "Context (cx : Z).",
    "Require Import List.", "Import Z.", "Open Scope nat_scope.", "Close Scope Z_scope.",
    "Notation \"'zz'\" := 0.", "Infix \"+++\" := Z.add (at level 50).", "Set Printing All.",
    "Arguments Z.add : simpl never.", "Opaque Z.add.", "Transparent Z.add.", "Section S.", "Module M.",
    "Program Definition pg : Z := 0.", "Instance in1 : Inhabited Z := {| inhabitant := 0 |}.",
    "Class cl1 := { cv : Z }.", "Coercion Z.of_nat : nat >-> Z.", "Canonical Structure cs := 0.",
    "Lemma ab : True. Proof. Abort.", "Hint Resolve Z.add_0_r : core.",
    "Coercion cc := 0.", "#[canonical] Definition cd := 0.", "Ltac ltr ::= idtac.",
    "Fixpoint ev (n : nat) : bool := match n with 0%nat => true | S m => od m end"
    " with od (n : nat) : bool := match n with 0%nat => false | S m => ev m end.",
    "Inductive ei : nat -> Prop := e0 : ei 0 with oi : nat -> Prop := o1 : oi 1.",
    "Theorem tw1 : True with tw2 : True.", "Ltac la := idtac with lb := idtac.",
]


def test_every_allowed_kind_is_accepted(env):
    report = env.check("\n".join(ALLOWED.values()))
    assert all(u.accepted for u in report.results), [(u.names, u.status, u.reason) for u in report.results]
    assert len(report.results) == len(ALLOWED) + 1  # hw1 is a lemma and a hint


@pytest.mark.parametrize("code", REJECTED)
def test_every_forbidden_kind_is_rejected(env, code):
    report = env.check(code)
    assert [u.status for u in report.results] == ["rejected"], (code, report.results)


def test_names_that_already_resolve_are_rejected(env):
    # framed is local to the VC; Z_lt_le_dec comes from Stdlib.
    report = env.check("""
Definition framed (m : Z -> Z) := True.
Lemma Z_lt_le_dec : True. Proof. exact I. Qed.
""")
    assert statuses(report) == {"framed": "name-exists", "Z_lt_le_dec": "name-exists"}
    assert "Z_lt_le_dec" in report.feedback()


def test_tactic_names_must_be_new(env):
    # Exercise existing tactic names, duplicate declarations, and tactic redefinitions.
    report = env.check("""
Ltac lia := idtac.
Ltac crush := intros.
Ltac crush := idtac.
Ltac crush ::= idtac.
Ltac fresh_tac := intros; lia.
""")
    assert [(u.names, u.status) for u in report.results] == [
        (["lia"], "name-exists"), (["crush"], "accepted"), (["crush"], "name-exists"),
        ([], "rejected"), (["fresh_tac"], "accepted"),
    ]


def test_the_target_name_is_reserved(env):
    report = env.check("""
Definition goal := 1.
Lemma uses_goal : goal = goal. Proof. reflexivity. Qed.
""")
    assert statuses(report) == {"goal": "name-exists", "uses_goal": "uses-removed"}
    assert "theorem to prove" in report.feedback()


def test_failed_proofs_fall_back_to_auto_tactics_then_admitted(env):
    report = env.check("""
Lemma l1 : forall x, is_sint32 x -> x < 2147483648. Proof. unfold is_sint32; intros; lia. Qed.
Lemma l2 : forall x : Z, x + 0 = x. Proof. intros. reflexivity. Qed.
Fixpoint sumn (n : nat) : nat := match n with 0%nat => 0%nat | S m => (n + sumn m)%nat end.
Lemma l3 : forall n, (2 * sumn n = n * (n + 1))%nat. Proof. reflexivity. Qed.
Lemma uses_l3 : (2 * sumn 3 = 3 * 4)%nat. Proof. apply l3. Qed.
""")
    assert statuses(report) == {
        "l1": PROVED, "l2": PROVED_BY_AUTO, "sumn": "accepted", "l3": ADMITTED, "uses_l3": PROVED,
    }
    assert [u.names for u in report.admitted] == [["l3"]]
    assert "l3" in report.feedback() and "l1" not in report.feedback()


def test_code_using_a_rejected_definition_is_removed(env):
    report = env.check("""
Definition bad := undefined_thing.
Lemma uses_bad : bad = bad. Proof. reflexivity. Qed.
""")
    assert statuses(report) == {"bad": "ill-typed", "uses_bad": "uses-removed"}


def test_hints_ltac_and_queries(env):
    report = env.check("""
Lemma l1 : forall x, is_sint32 x -> x < 2147483648. Proof. unfold is_sint32; intros; lia. Qed.
#[export] Hint Resolve l1 : core.
Hint Resolve l1 : core.
Ltac crush := intros; lia.
Check l1.
""")
    assert [u.status for u in report.results] == [PROVED, "accepted", "rejected", "accepted", "ignored"]


def test_theorem_check_detects_a_shadowed_library_constant(tmp_path):
    path = tmp_path / "negb.v"
    path.write_text("Theorem goal : forall b : bool, negb (negb b) = b.\nProof.\nAdmitted.\n")
    with LemmaChecker(path, library_paths=[]) as env:
        assert env._theorem_unchanged(["Lemma ok : True. Proof. exact I. Qed."])
        assert not env._theorem_unchanged(["Definition negb (b : bool) := b."])
        assert statuses(env.check("Definition negb (b : bool) := b.")) == {"negb": "name-exists"}


def test_assembled_vc_compiles_with_lemmas_before_the_theorem(env, tmp_path):
    report = env.check("""
Lemma l1 : forall x, is_sint32 x -> x < 2147483648. Proof. unfold is_sint32; intros; lia. Qed.
Fixpoint sumn (n : nat) : nat := match n with 0%nat => 0%nat | S m => (n + sumn m)%nat end.
Lemma l3 : forall n, (2 * sumn n = n * (n + 1))%nat. Proof. reflexivity. Qed.
""")
    env.accept(report)
    second = env.check("Lemma l4 : forall x, is_sint32 x -> x - 1 < 2147483648. Proof. intros x H; apply l1 in H; lia. Qed.")
    assert statuses(second) == {"l4": PROVED}
    env.accept(second)
    assert env.admitted == ["l3"]

    merged = env.assemble()
    assert merged.index("Lemma l1") < merged.index("Lemma l4") < merged.index("Theorem goal")
    assert "Lemma l3 : forall n, (2 * sumn n = n * (n + 1))%nat.\nProof. Admitted." in merged
    out = tmp_path / "Merged.v"
    out.write_text(merged)
    result = subprocess.run(["coqc", out.name], cwd=tmp_path, capture_output=True, text=True)
    assert result.returncode == 0, result.stderr


def test_llm_context_lists_the_vc_declarations_the_target_uses(tmp_path):
    path = tmp_path / "context.v"
    path.write_text("""From Stdlib Require Import ZArith Lia.
Open Scope Z_scope.
Definition base_val (x : Z) : Z := x + 1.
Definition unused (x : Z) : Z := x.
Definition wrap (x : Z) : Z := base_val x * 2.
Lemma wrap_pos : forall x, 0 <= x -> 0 < wrap x.
Proof. intros; unfold wrap, base_val; lia. Qed.
Theorem goal : forall x, wrap x = 2 * x + 2.
Proof.
Admitted.
""")
    with LemmaChecker(path, library_paths=[]) as env:
        assert [name for name, _ in env.local_dependencies()] == ["base_val", "wrap"]
        assert env.library_dependencies() == []  # Z.add and friends are under the excluded Stdlib prefix
        text = env.llm_context().text()
        assert text.index("Definition base_val (x : Z) : Z := x + 1.") < text.index("Definition wrap")
        assert "unused" not in text
        assert "wrap_pos" in text


def test_library_definitions_are_found_through_the_vc_declarations(tmp_path):
    lib = tmp_path / "lib"
    lib.mkdir()
    (lib / "Defs.v").write_text("Definition lib_double (n : nat) : nat := n + n.\n")
    subprocess.run(["coqc", "-R", ".", "Lib", "Defs.v"], cwd=lib, check=True, capture_output=True)
    path = tmp_path / "uses_lib.v"
    path.write_text("""From Lib Require Import Defs.
Definition local_quad (n : nat) : nat := lib_double (lib_double n).
Theorem goal : local_quad 1 = 4.
Proof.
Admitted.
""")
    with LemmaChecker(path, library_paths=[{"path": str(lib), "name": "Lib"}]) as env:
        assert [name for name, _ in env.local_dependencies()] == ["local_quad"]
        assert env.library_dependencies() == ["Lib.Defs.lib_double"]
