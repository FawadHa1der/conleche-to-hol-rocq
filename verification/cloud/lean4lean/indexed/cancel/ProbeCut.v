(** One argument at a time. The argument may itself depend on variables
    in the smaller context. Only the left application is observed in the
    extension. If its result is proof-valued, even that test is redundant. *)
From Cancel Require Export Fresh.
From LeanPort Require Import PatternConfluence.
From Joint Require Import StrengthReduction.
From Reach Require Retract Focus.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation cl := (VEnvWF_closed Retract.wf).

Theorem application_cut U r G H A D x y a :
  VCtxLift' r G H -> VCtxWF model U G -> VCtxWF model U H ->
  VHasType model U [] x (VForallE A D) ->
  VHasType model U [] y (VForallE A D) ->
  VIsDefEqU model U H x y -> VHasType model U G a A ->
  (Visible U H (VApp x (vlift' r a)) \/ VHasType model U G (vinst0 D a) prop) ->
  VIsDefEq model U G (VApp x a) (VApp y a) (vinst0 D a).
Proof.
  intros cut wg wh tx ty eq ta test.
  pose proof (VHasType_app (VIsDefEq_weak0 G cl tx) ta) as xa.
  pose proof (VHasType_app (VIsDefEq_weak0 G cl ty) ta) as ya.
  destruct test as [vis|proof]; [|exact (VDF_proofIrrel proof xa ya)].
  pose proof (vlift_fixes_zero r) as fixed.
  destruct (closed_typed tx) as [cx [ca _]].
  pose proof (proj1 (closed_typed ty)) as cy.
  pose proof (VIsDefEq_weak' cl cut ta) as big.
  rewrite (@vclosedN_vlift'_eq 0 r A ca fixed) in big.
  pose proof (align_eq wh (VIsDefEq_weak0 H cl tx) eq) as xy.
  refine (visible_cut cut wg wh xa ya _ _); cbn [vlift'];
    rewrite (@vclosedN_vlift'_eq 0 r x cx fixed).
  - exact vis.
  - rewrite (@vclosedN_vlift'_eq 0 r y cy fixed).
    exact (ex_intro _ _ (VDF_appDF xy big)).
Qed.

(** The function equality can be known before introducing the probe
    telescope. Its type need not have been specified in that context. *)
Lemma prefix_closed U G H A D x y :
  VHasType model U [] x (VForallE A D) ->
  VHasType model U [] y (VForallE A D) ->
  VIsDefEqU model U H x y -> VIsDefEqU model U (G ++ H) x y.
Proof.
  intros tx ty [T h].
  pose proof (VIsDefEq_weakN cl h (@VCtxLiftN_zero (length G) G H eq_refl)) as k.
  rewrite (@vclosedN_vliftN_eq x _ 0 (proj1 (closed_typed tx))),
    (@vclosedN_vliftN_eq y _ 0 (proj1 (closed_typed ty))) in k.
  exact (ex_intro _ _ k).
Qed.

Theorem field_cut U u D x y :
  vlevel_wf U u ->
  VHasType model U [] x (VForallE B D) ->
  VHasType model U [] y (VForallE B D) ->
  VIsDefEqU model U [bottom_at u] x y ->
  (Visible U [prop;bottom_at u] (VApp x (VApp C (VBVar 0))) \/
   VHasType model U [prop] (vinst0 D (VApp C (VBVar 0))) prop) ->
  VIsDefEq model U [prop] (VApp x (VApp C (VBVar 0))) (VApp y (VApp C (VBVar 0)))
    (vinst0 D (VApp C (VBVar 0))).
Proof.
  intros w tx ty h test.
  pose proof (@VCtxLiftN_succ 1 0 [] [bottom_at u] prop (VCtxLiftN_one (bottom_at u) [])) as cut.
  pose proof (proj1 (VCtxLiftN_iff_VCtxLift' _ _ _ _ ) cut) as r.
  pose proof (@strat_cons model U [] _ _ I (VHasType_sort model U [] VLZero I)) as small.
  pose proof (strat_cons (bottom_wf w) (VHasType_sort model U _ VLZero I)) as big.
  pose proof (VHasType_app (tc Focus.known _) (@VDF_bvar model U _ _ _ (VLookupZero prop []))) as cp.
  exact (application_cut r small big tx ty (prefix_closed [prop] tx ty h) cp test).
Qed.

Print Assumptions application_cut.
Print Assumptions prefix_closed.
Print Assumptions field_cut.
