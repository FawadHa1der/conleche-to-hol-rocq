(** The axiom can be admitted FIRST. In this order no intermediate
    prefix needs to pass through the unproved certification question
    for the original positive inductive block. *)
From Cancel Require Export Alternative.
From LeanPort Require Import Syntax Checker Declarations Inductive EnvDeclTheory
  PatternConfluence InjectivityPreservation.
From Joint Require Import PrefixMatchRead PrefixMatchBridge MotiveDeclHistory
  PureMoreTransport BlockWeakening Injectivity.
From Joint Require Singleton.
From FibreCheck Require Origin.
From Reach Require Probe Read Batch Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition A :=
  match venv_add_const venv_empty key Omega.sig with
  | Some v => v
  | None => venv_empty
  end.

Definition ind := Positive.decl 1 (VLParam 0).
Definition T :=
  match venv_add_induct A ind with
  | Some v => v
  | None => venv_empty
  end.
Definition base := Probe.base ++ [Alternative.row].
Definition trace := [VDInduct ind;ax].
Definition output := Alternative.bad :: base.

Lemma axiom_run : check_declarations 12 [] [Alternative.request] = Accept [Alternative.row].
Proof. reflexivity. Qed.

Lemma axiom_certified : certified [Alternative.row] [ax] A.
Proof.
  assert (valid : VConstantWF venv_empty Omega.sig).
  { split; [exact (bottom_type venv_empty 1 (VLParam 0) [] (Nat.lt_0_succ 0))|].
    exact (proj2 validity). }
  assert (a : venv_add_const venv_empty key Omega.sig = Some A) by reflexivity.
  constructor.
  - reflexivity.
  - exact (VEnvDeclsWF_decl (@VDeclWF_axiom venv_empty A (Build_VConstVal Omega.sig key)
      valid a) (PrefixMatchBridge.history start)).
  - exact (DefEqInjectivity_add_const VEnvWF_empty empty_injectivity valid a).
Qed.

Lemma generated :
  admit_inductive 8 [Alternative.row] [Probe.family1] [Probe.ctor] [Probe.recd] = Accept base.
Proof. reflexivity. Qed.

Lemma loaded : Origin.reachable base.
Proof.
  exact (Origin.inductive (Origin.ordinary Origin.initial axiom_run) generated).
Qed.

Theorem history : VEnvDeclsWF trace T.
Proof.
  assert (added : venv_add_induct A ind = Some T) by reflexivity.
  pose proof (independent_block (@Positive.declaration_wf 1 (VLParam 0) (Nat.lt_0_succ 0)) added) as w.
  exact (VEnvDeclsWF_decl (VDeclWF_induct w added)
    (PrefixMatchBridge.history axiom_certified)).
Qed.

Lemma lookup n : venv_constants T n = venv_constants Omega.E n.
Proof.
  change ((if name_eqb n F then Some (Build_VConstant 1 (recTy (VLParam 0)))
    else if name_eqb n Singleton.maker then Some cSig
    else if name_eqb n Singleton.owner then Some bSig
    else if name_eqb n key then Some Omega.sig else None) =
    (if name_eqb n key then Some Omega.sig else venv_constants model n)).
  destruct (name_eqb n key) eqn:eqn.
  - apply name_eqb_eq in eqn. subst n. reflexivity.
  - reflexivity.
Qed.

Theorem same : SameTheory Omega.E T.
Proof.
  assert (toT : venv_ordered Omega.E T).
  { split; [intros n ci e; now rewrite lookup|intros df h; exact h]. }
  assert (toE : venv_ordered T Omega.E).
  { split; [intros n ci e; now rewrite lookup in e|intros df h; exact h]. }
  split; intros U G x y D h; [exact (VEnvOrdered_preserve_VIsDefEq toT h)|exact (VEnvOrdered_preserve_VIsDefEq toE h)].
Qed.

Lemma cert : DefEqInjectivity Omega.E -> certified base trace T.
Proof.
  intro inj. constructor; [reflexivity|exact history|].
  exact (same_theory_preserves Omega.wf (VEnvDeclsWF_to_VEnvWF history) same inj).
Qed.

Lemma last_run :
  check_declarations 12 base [Probe.request] = Accept output.
Proof. reflexivity. Qed.

Theorem failed : ~realizable output.
Proof.
  assert (a : admit 12 base Probe.request = Accept output) by reflexivity.
  assert (p : scan base = Some trace) by reflexivity.
  intro h. pose proof (proj2 (Batch.extension p history a (proj1 Alternative.bad_read)) h) as ty.
  exact (@Alternative.impossible 0 (proj2 same 0 [] Read.value Read.value Read.target ty)).
Qed.

Theorem certified_path : DefEqInjectivity Omega.E ->
  certified [] [] venv_empty /\
  check_declarations 12 [] [Alternative.request] = Accept [Alternative.row] /\
  certified [Alternative.row] [ax] A /\
  admit_inductive 8 [Alternative.row] [Probe.family1] [Probe.ctor] [Probe.recd] = Accept base /\
  Origin.reachable base /\ certified base trace T /\
  check_declarations 12 base [Probe.request] = Accept output /\
  scan (firstn 1 output) = Some [Read.fresh] /\
  scan output = Some (Read.fresh :: trace) /\
  Origin.reachable output /\ ~realizable output /\ ~certifiable output.
Proof.
  intro inj. exact (conj start (conj axiom_run (conj axiom_certified (conj generated
    (conj loaded (conj (cert inj) (conj last_run (conj eq_refl (conj eq_refl
      (conj (Origin.ordinary loaded last_run)
        (conj failed (fun bad => failed (realize bad))))))))))))).
Qed.

Print Assumptions axiom_run.
Print Assumptions axiom_certified.
Print Assumptions generated.
Print Assumptions loaded.
Print Assumptions history.
Print Assumptions lookup.
Print Assumptions same.
Print Assumptions cert.
Print Assumptions last_run.
Print Assumptions failed.
Print Assumptions certified_path.
