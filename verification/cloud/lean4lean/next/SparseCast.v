(** Sharp bounds for typing a sort as a proposition and using a
    sort as a function. A type reached through a chain of conversions
    has a single graph value even if the path crosses different ranks. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratClosed StrengthClosed
  Spectrum Overlap Universal Fragment SparseGraph SparseUniverse SparseEval SparseSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Definition interpreted (n : nat) (E : VEnv) :=
  forall W G e f A, VIsDefEq E W G e f A -> forall ls, Valid n ls G e f A.

Lemma rules_interpreted n E : valid_rules n E -> interpreted n E.
Proof. intros valid W G e f A h. exact (sparse_sound valid h). Qed.

Section Boundary.

Context {E : VEnv} {n : nat} (wf : VEnvWF E) (sem : interpreted n E).

Lemma cast_eqv W G A B :
  cast_path E W G A B -> forall ls s, Env n ls G s ->
    eqv (eval n ls s A) (eval n ls s B).
Proof.
  induction 1 as [A B u h|A B C _ ih _ jh]; intros ls s g.
  - exact (proj1 (@sem _ _ _ _ _ h ls s g)).
  - exact (eqv_trans (ih _ _ g) (jh _ _ g)).
Qed.

Lemma sort_cast W G u T :
  VCtxWF E W G -> VHasType E W G (VSort u) T ->
  forall ls s, Env n ls G s ->
    eqv (U n (S (vlevel_eval ls u))) (eval n ls s T).
Proof.
  intros wg h.
  destruct (peel_cast wf wg
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg h)))) as [S [core path]].
  inversion core; subst. intros ls s g.
  match goal with eq : vlevel_equiv u _ |- _ => rewrite (eq ls) end.
  exact (cast_eqv path g).
Qed.

Lemma prop_bound W G u :
  VCtxWF E W G -> VHasType E W G (VSort u) prop -> fragment n (VSort u).
Proof.
  intros wg h ls. specialize (sort_cast wg h (@env_empty n ls G)) as eq.
  destruct (le_lt_dec n (S (S (vlevel_eval ls u)))) as [high|low]; [|exact low].
  exfalso. exact (@u_apart _ _ high (Nat.lt_0_succ _) eq).
Qed.

Lemma product_bound W G u A B :
  VCtxWF E W G -> VHasType E W G (VSort u) (VForallE A B) ->
  fragment n (VSort u).
Proof.
  intros wg h ls. specialize (sort_cast wg h (@env_empty n ls G)) as eq.
  destruct (le_lt_dec n (S (S (vlevel_eval ls u)))) as [high|low]; [|exact low].
  destruct (@u_marker _ _ high) as [t [a apart]].
  exfalso. exact (apart _ _ (proj1 (eq t) a)).
Qed.
Context (sel : at_number E n).

Theorem sort_iff W G u :
  VCtxWF E W G ->
  (VHasType E W G (VSort u) prop <-> vlevel_wf W u /\ fragment n (VSort u)).
Proof.
  intros wg. split.
  - intro h. exact (conj (VIsDefEq_sort_inv_l h) (prop_bound wg h)).
  - intros [wu b]. pose proof (b []) as hi.
    exact (sort_prop wf sel ltac:(lia) wg b wu).
Qed.

(** A typable argument may be of arbitrarily high rank. The result
    can be assigned every proposition when the operator is low enough. *)
Lemma apply_sort W G u x P :
  VCtxWF E W G -> VHasType E W G (VSort u) prop ->
  VExprWF E W G x -> VHasType E W G P prop ->
  VHasType E W G (VApp (VSort u) x) P.
Proof.
  intros wg h [T tx] p. pose proof (prop_bound wg h []) as hi.
  pose proof (@downward E n 1 wf ltac:(lia) sel) as one.
  pose proof (prop_self wf (@downward E n 3 wf ltac:(lia) sel) wg) as form.
  destruct (VIsDefEq_isType wf wg tx) as [v a].
  pose proof (strat_prop_product (VIsDefEq_sort_r wf wg a) a
    (VIsDefEq_weak T (VEnvWF_closed wf) p)) as prod.
  pose proof (VHasType_app (prop_cast wf one wg form prod h) tx) as out.
  now rewrite vinst0_vlift in out.
Qed.

Theorem sort_application_iff W G u x :
  VCtxWF E W G ->
  (VExprWF E W G (VApp (VSort u) x) <->
    vlevel_wf W u /\ fragment n (VSort u) /\ VExprWF E W G x).
Proof.
  intros wg. split.
  - intro app. destruct (VExprWF_app_inv wf wg app) as [A [B [f tx]]].
    exact (conj (VIsDefEq_sort_inv_l f)
      (conj (product_bound wg f) (ex_intro _ A tx))).
  - intros [wu [r xok]]. exists strat_bottom.
    exact (apply_sort wg (proj2 (sort_iff u wg) (conj wu r))
      xok (strat_bottom_typed E W G)).
Qed.

Theorem stuck_iff W G u :
  VCtxWF E W G ->
  (VExprWF E W G (VApp (VSort u) (VSort u)) <->
    vlevel_wf W u /\ fragment n (VSort u)).
Proof.
  intros wg. rewrite sort_application_iff by exact wg. split.
  - intros [w [h _]]. exact (conj w h).
  - intros [w h]. exact (conj w (conj h (ex_intro _ _ (VHasType_sort E W G u w)))).
Qed.

Lemma fragment_number W k :
  (vlevel_wf W (strat_numeral k) /\ fragment n (VSort (strat_numeral k))) <->
    S (S (S k)) <= n.
Proof.
  split.
  - intros [_ r]. specialize (r []). now rewrite strat_numeral_eval in r.
  - intro hi. split.
    + exact (@vlevel_wf_mono 0 W _ (Nat.le_0_l W) (strat_numeral_wf k)).
    + intro ls. now rewrite strat_numeral_eval.
Qed.

Corollary sort_number_iff W G k :
  VCtxWF E W G ->
  (VHasType E W G (VSort (strat_numeral k)) prop <-> S (S (S k)) <= n).
Proof.
  intro wg. rewrite sort_iff by exact wg. apply fragment_number.
Qed.

Corollary stuck_number_iff W G k :
  VCtxWF E W G ->
  (VExprWF E W G (VApp (VSort (strat_numeral k)) (VSort (strat_numeral k))) <->
    S (S (S k)) <= n).
Proof.
  intro wg. rewrite stuck_iff by exact wg. apply fragment_number.
Qed.
End Boundary.

Print Assumptions rules_interpreted.
Print Assumptions cast_eqv.
Print Assumptions sort_cast.
Print Assumptions prop_bound.
Print Assumptions product_bound.
Print Assumptions sort_iff.
Print Assumptions apply_sort.
Print Assumptions sort_application_iff.
Print Assumptions stuck_iff.
Print Assumptions sort_number_iff.
Print Assumptions stuck_number_iff.
