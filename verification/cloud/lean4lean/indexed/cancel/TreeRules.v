(** Connect finite computation paths to comparison trees. At a bottom
    binder, a tree directly recovers the equality at the independently
    supplied closed type. *)
From Cancel Require Export Trees Compute Typed.
From Joint Require Import StrengthReduction.
From LeanPort Require Import PatternConfluence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma reduce_refl U G x : Reduce U G x x.
Proof.
  intros r H a T cut wg wh same h. exists a. exact (conj same h).
Qed.

Lemma rebuild_refl U G x : Rebuild U G x x.
Proof.
  intros r H a b T cut wg wh l h ta tb.
  assert (same : a = b) by (apply (proj1 (vlift'_inj r a b)); now rewrite <- l, <- h).
  now subst b.
Qed.

Lemma compare_steps U G x y p q :
  Steps x p -> Steps y q -> Compare U G p q -> Compare U G x y.
Proof.
  intros left right tree.
  exact (c_wh (@steps_reduce U G x p left) (@steps_reduce U G y q right) tree).
Qed.

Lemma compare_spine U G x y :
  VCtxWF model U G -> CompareNeutral U G x y -> Compare U G x y.
Proof.
  intros wg spine. apply (@c_ctx U G x y [] wg).
  now rewrite !vliftN_zero.
Qed.

Lemma compare_B U G : VCtxWF model U G -> Compare U G B B.
Proof. intro wg. apply (compare_spine wg). unfold B. apply c_const. constructor. Qed.

Lemma compare_tag U G p q : VCtxWF model U G ->
  Compare U G p q -> Compare U G (VApp C p) (VApp C q).
Proof.
  intros wg tree. apply (compare_spine wg). apply c_app; [|exact tree].
  unfold C. apply c_const. constructor.
Qed.

Theorem compare_lambda U u x y T : vlevel_wf U u ->
  VHasType model U [] x T -> VHasType model U [] y T ->
  Compare U [bottom_at u] x y -> VIsDefEq model U [] x y T.
Proof.
  intros wu tx ty tree.
  pose proof (@VCtxLiftN_one (bottom_at u) []) as ins.
  pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _) ins) as step.
  refine (transport step I (conj I (bottom_type model U u [] wu)) tx ty _).
  rewrite !vlift'_consN_skipN, (@vclosedN_vliftN_eq x _ 0 (proj1 (closed_typed tx))),
    (@vclosedN_vliftN_eq y _ 0 (proj1 (closed_typed ty))).
  exact tree.
Qed.

Print Assumptions reduce_refl.
Print Assumptions rebuild_refl.
Print Assumptions compare_steps.
Print Assumptions compare_spine.
Print Assumptions compare_B.
Print Assumptions compare_tag.
Print Assumptions compare_lambda.
