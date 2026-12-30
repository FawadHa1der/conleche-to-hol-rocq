(** Exact price of reflecting closed equalities through a fresh filler.
    "Old" is purely syntactic. We assume neither endpoint has a type
    in the original theory. The common type in the extended theory is
    existential and may even mention the new constant. *)
From Cancel Require Export Reflection.
From LeanPort Require Import InjectivityPreservation.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition reflects_closed A E c :=
  forall U x y, vclosed x -> vclosed y ->
    vexpr_no_const c x -> vexpr_no_const c y ->
    VIsDefEqU E U [] x y -> VIsDefEqU A U [] x y.

(** Forward implication works for any newly declared constant. *)
Theorem reflect_fresh A E c ci :
  VEnvWF A -> VConstantWF A ci -> venv_add_const A c ci = Some E ->
  DefEqInjectivity A -> reflects_closed A E c.
Proof.
  intros wf ty add inj U x y cx cy nx ny [T eq].
  destruct (@abstract_eq A E c ci wf ty add U [] x y T I eq)
    as (d&vs&_&_&_&_&_&_&wh&h).
  rewrite (erase_c_no_const _ _ nx), (erase_c_no_const _ _ ny) in h.
  set (H := ac_cbot ci vs).
  assert (w : VCtxLiftN (length H) 0 [] H).
  { replace H with (H ++ []) at 2 by apply app_nil_r. exact (VCtxLiftN_zero _ _ eq_refl). }
  apply (proj1 (defeq_weakN_iff inj wh w)).
  rewrite (@vclosedN_vliftN_eq x _ _ cx), (@vclosedN_vliftN_eq y _ _ cy).
  eexists. exact h.
Qed.

(** In the other direction, fill the one missing variable. Both endpoints
    must be free of c because they occur in a derivation over A, even
    though that derivation may use the bottom variable internally. *)
Theorem reflect_bottom A E c :
  VEnvWF A -> venv_add_const A c omega = Some E ->
  reflects_closed A E c -> closed_bottom_conservative A.
Proof.
  intros wf add reflect U u x y wu cx cy [T eq].
  pose proof (ac_none add) as absent.
  destruct (VEnvWF_no_const wf absent) as [cs ds].
  assert (clean : Forall (vexpr_no_const c) [bottom_at u]) by repeat constructor.
  destruct (VIsDefEq_no_const absent cs ds clean eq) as (nx&ny&_).
  apply (reflect U x y cx cy nx ny).
  pose proof (omega_at (ac_const1 add) wu) as ta.
  pose proof (VIsDefEq_instN (VEnvWF_closed (ac_wf1 wf (omega_valid A) add)) ta
    (VEnvOrdered_preserve_VIsDefEq (ac_ord add) eq)
    (VCtxInstN_zero [] (VConst c [u]) (bottom_at u))) as low.
  rewrite (@vclosedN_vinst_eq x _ _ cx), (@vclosedN_vinst_eq y _ _ cy) in low.
  eexists. exact low.
Qed.

Theorem reflect_iff A E c :
  VEnvWF A -> venv_add_const A c omega = Some E ->
  SortedSortInjectivity A -> SortedPiCancellation A -> SortedHeadDisjoint A ->
  (DefEqInjectivity A <-> reflects_closed A E c).
Proof.
  intros wf add ss pi apart. split.
  - exact (reflect_fresh wf (omega_valid A) add).
  - intro reflect.
    pose proof (reflect_bottom wf add reflect) as closed.
    apply (proj2 (injectivity_iff_constant wf)).
    exact (conj ss (conj pi (conj apart
      (closed_to_constant wf (pi_implies_cast_fibers wf pi) closed)))).
Qed.

Print Assumptions reflect_fresh.
Print Assumptions reflect_bottom.
Print Assumptions reflect_iff.
