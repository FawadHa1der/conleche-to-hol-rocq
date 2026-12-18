(** Comparing two abstractions or a single abstraction against a
    neutral. A fresh variable costs at most one additional unit; the
    opposing lambda releases two. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas.
From Joint Require Import SubjectSpine StrengthNorm StrengthBounds
  StrengthDecIntro StratDecSpec.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

From Joint Require Import ReadBinders StratUnique SepCancel.

Lemma norm_move {U G A b C d T n} :
  VCtxWF E U G -> VHasType E U G (VLam A b) T -> VHasType E U G (VLam C d) T ->
  Norm U (C :: G) d n -> Norm U (A :: G) d n.
Proof.
  intros wg tx ty nd.
  destruct (small_lambda wg tx) as [u [R [ha [hb [p ab]]]]].
  destruct (small_lambda wg ty) as [v [S [hc [hd [q cd]]]]].
  pose proof (strat_empty_sorted_trans wg (ex_intro _ p ab)
    (ex_intro _ q (VDF_symm cd))) as eq.
  destruct (@empty_sorted_pi _ _ _ _ _ _ wg eq) as [[s dom] _].
  exact (norm_cast (VDF_symm dom) nd).
Qed.

Theorem settle_lam {c k U G A B C D T i j} :
  Success c k -> 2*S i + 2*S j <= k ->
  VCtxWF E U G -> VHasType E U G (VLam A B) T -> VHasType E U G (VLam C D) T ->
  Norm U G A i -> Norm U (A :: G) B i -> Norm U G C j -> Norm U (C :: G) D j ->
  Settles (fun n => c n (A :: G) B D) (VIsDefEqU E U G (VLam A B) (VLam C D)).
Proof.
  intros ih le wg tx ty na nb nc nd.
  destruct (compare_lam_iff wg tx ty) as [wa [[R [tb td]] iff]].
  pose proof (norm_move wg tx ty nd) as nd'.
  exact (settles_iff
    (@ih U _ _ _ R (2*i) (2*j) ltac:(lia) wa tb td (b_norm nb) (b_norm nd')) iff).
Qed.

Theorem settle_eta_l {c k U G A b y T i j} :
  Success c k -> 2*S i + 2*j <= k ->
  VCtxWF E U G -> VHasType E U G (VLam A b) T -> VHasType E U G y T ->
  Norm U (A :: G) b i -> NormNeutral U G y j ->
  Settles (fun n => c n (A :: G) b (fresh_apply y)) (VIsDefEqU E U G (VLam A b) y).
Proof.
  intros ih le wg tx ty nb ny.
  destruct (compare_eta_iff wg tx ty) as [wa [[R [tb td]] iff]].
  exact (settles_iff
    (@ih U _ _ _ R (2*i) (2*j+1) ltac:(lia) wa tb td (b_norm nb) (bound_fresh A ny)) iff).
Qed.

Theorem settle_eta_r {c k U G x A b T i j} :
  Success c k -> 2*i + 2*S j <= k ->
  VCtxWF E U G -> VHasType E U G x T -> VHasType E U G (VLam A b) T ->
  NormNeutral U G x i -> Norm U (A :: G) b j ->
  Settles (fun n => c n (A :: G) (fresh_apply x) b) (VIsDefEqU E U G x (VLam A b)).
Proof.
  intros ih le wg tx ty nx nb.
  destruct (compare_eta_iff wg ty tx) as [wa [[R [tb td]] iff]].
  apply (settles_iff
    (@ih U _ _ _ R (2*i+1) (2*j) ltac:(lia) wa td tb (bound_fresh A nx) (b_norm nb))).
  split; intro h; apply VIsDefEqU_symm; apply iff; now apply VIsDefEqU_symm.
Qed.

Print Assumptions settle_lam.
Print Assumptions settle_eta_l.
Print Assumptions settle_eta_r.
