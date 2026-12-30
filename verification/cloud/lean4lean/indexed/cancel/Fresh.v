(** Closed arguments cannot replace a fresh variable in the final test.
    The exact distinction persists under every well-formed extension,
    including the context with an arbitrary bottom assumption. *)
From Cancel Require Export Frontier.
From Joint Require Import StrengthReduction StrengthClosed.
From LeanPort Require Import PatternConfluence.
From Reach Require Retract Focus Gap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma fresh U G A D x y : VIsDefEq model U G x y (VForallE A D) ->
  VIsDefEq model U (A::G) (eta_tail x) (eta_tail y) D.
Proof.
  intro eq.
  pose proof (@VDF_appDF model U (A::G) (vlift x) (vlift y) (VBVar 0) (VBVar 0)
    (vlift A) (vliftN 1 1 D) (VIsDefEq_weak A (VEnvWF_closed Retract.wf) eq)
    (VDF_bvar (VLookupZero A G))) as h.
  unfold vinst0 in h. now rewrite vinst_vliftN_bvar0 in h.
Qed.

Lemma reflect_fresh U G A D x y :
  VCtxWF model U G ->
  VHasType model U G x (VForallE A D) ->
  VHasType model U G y (VForallE A D) ->
  VIsDefEq model U (A::G) (eta_tail x) (eta_tail y) D ->
  VIsDefEq model U G x y (VForallE A D).
Proof.
  intros wg tx ty h.
  destruct (VIsDefEq_isType Retract.wf wg tx) as [u t].
  destruct (proj1 (VHasType_forallE_inv Retract.wf t)) as [v a].
  exact (VDF_trans (VDF_symm (VDF_eta tx))
    (VDF_trans (VDF_lamDF a h) (VDF_eta ty))).
Qed.

Definition fresh_test := forall U u v A D x y,
  vlevel_wf U u -> VHasType model U [] (VForallE A D) (VSort v) ->
  ~ vlevel_equiv v VLZero ->
  VHasType model U [] x (VForallE A D) -> VHasType model U [] y (VForallE A D) ->
  VIsDefEq model U [A;bottom_at u] (eta_tail x) (eta_tail y) D ->
  VIsDefEq model U [A] (eta_tail x) (eta_tail y) D.

Theorem fresh_iff : DefEqInjectivity model <-> fresh_test.
Proof.
  rewrite functions_iff. split.
  - intros f U u v A D x y wu t c tx ty h.
    exact (fresh (f U u v A D x y wu t c tx ty (ex_intro _ _
      (reflect_fresh (bottom_wf wu) (typed_under u tx) (typed_under u ty) h)))).
  - intros f U u v A D x y wu t c tx ty h.
    exact (@reflect_fresh U [] _ _ _ _ I tx ty (f U u v A D x y wu t c tx ty
      (fresh (align_eq (bottom_wf wu) (typed_under u tx) h)))).
Qed.

Lemma neutral_apart U G i p : VCtxWF model U G ->
  ~ VIsDefEqU model U G (VBVar i) (VApp C p).
Proof.
  intros wg [T h].
  destruct (tag_head wg (ex_intro _ _ (VDF_symm h))) as [q [X _]]. inversion X.
Qed.

Theorem always_apart U G : VCtxWF model U G ->
  ~ VIsDefEqU model U G identity rebuild.
Proof.
  intros wg h.
  pose proof (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
    (proj1 closed_extensionality_fails)) as left.
  pose proof (@VIsDefEq_instL model 0 U [] _ _ _ _ (Forall_nil _)
    (proj1 (proj2 closed_extensionality_fails))) as right.
  pose proof (VEnvWF_closed Retract.wf) as cl.
  assert (l : VHasType model U G identity endo) by exact (VIsDefEq_weak0 G cl left).
  assert (r : VHasType model U G rebuild endo) by exact (VIsDefEq_weak0 G cl right).
  pose proof (align_eq wg l h) as eq.
  pose proof (strat_cons wg (@tb model U Focus.known G)) as ext.
  pose proof (@VDF_bvar model U _ _ _ (VLookupZero B G)) as b.
  destruct (VHasType_lam_inv Retract.wf wg r) as [_ [T body]].
  pose proof (VDF_beta (@VDF_bvar model U _ _ _ (VLookupZero B (B::G))) b) as a.
  pose proof (VDF_beta (VIsDefEq_weakN cl body (@VCtxLiftN_succ 1 0 G (B::G) B
    (VCtxLiftN_one B G))) b) as d.
  pose proof (fresh eq) as both.
  pose proof (align_eq ext (VIsDefEq_refl_r both) (ex_intro _ _ d)) as d'.
  exact (@neutral_apart U (B::G) 0 (Retract.extract (VBVar 0)) ext
    (ex_intro _ _ (VDF_trans (VDF_symm a) (VDF_trans both d')))).
Qed.

Theorem closed_probes_miss U u : vlevel_wf U u ->
  (forall x, VHasType model 0 [] x B ->
     VIsDefEq model 0 [] (VApp identity x) (VApp rebuild x) B) /\
  ~ VIsDefEqU model U [] (VLam (bottom_at u) identity) (VLam (bottom_at u) rebuild).
Proof.
  intros w. split; [exact (proj1 (proj2 (proj2 closed_extensionality_fails)))|].
  intro eq. destruct (@lambda_reflect model U [] (bottom_at u) identity rebuild
    Retract.wf (pi_implies_cast_fibers Retract.wf sorted_pi) I eq) as [wg h].
  exact (always_apart wg h).
Qed.

Theorem fresh_admission : fresh_test -> ~Gap.preserves.
Proof. intro h. exact (Gap.conditional (proj2 fresh_iff h)). Qed.

Print Assumptions fresh.
Print Assumptions reflect_fresh.
Print Assumptions fresh_iff.
Print Assumptions neutral_apart.
Print Assumptions always_apart.
Print Assumptions closed_probes_miss.
Print Assumptions fresh_admission.
