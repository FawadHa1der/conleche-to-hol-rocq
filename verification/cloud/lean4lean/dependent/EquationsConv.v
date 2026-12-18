(** Closure of unary candidates under conversion of the term's type
    and under weak-head expansion of a typed term. *)
From Joint Require Export EquationsComputable SepCoherence.
From Joint Require Import Subject.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Conversion.
Variable pi : SortedPiCancellation venv_empty.

Lemma val_conv {U G A B x u} : wf U G ->
  SortedEq venv_empty U G A B -> has U G A (VSort u) ->
  Val U G (VSort u) A -> Val U G A x -> Val U G B x.
Proof.
  intros wg [w eq] ta ma mx v T tb c.
  destruct (val_sort wg (VIsDefEq_sort_r VEnvWF_empty wg ta) ma) as [R d].
  assert (h : height U v = height U u).
  { transitivity (height U w).
    - exact (strat_empty_sort_unique wg tb (VIsDefEq_refl_r eq) _).
    - exact (strat_empty_sort_unique wg (VIsDefEq_refl_l eq) ta _). }
  rewrite h in c. apply (dec_unique pi wg (ex_intro _ w eq) d c x). exact (mx _ _ ta d).
Qed.

Theorem mem_conv {U G A B x u} :
  wf U G -> has U G x A -> SortedEq venv_empty U G A B ->
  has U G A (VSort u) -> Member U G (VSort u) A -> Member U G A x -> Member U G B x.
Proof.
  intros wg tx eq ta ma mx D wd.
  pose proof (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) ta
                             (VCtxLiftN_zero D G eq_refl)) as da.
  exact (val_conv wd (shift_sorted D eq) da (ma _ wd) (mx _ wd)).
Qed.

Lemma fin_wh_inv {U G x y} :
  wf U G -> VExprWF venv_empty U G x -> steps U G x y -> Fin U G y -> Fin U G x.
Proof.
  intros w tx s [n h]. exists n. exact (norm_wh_inv pi w tx s h).
Qed.

Lemma dec_wh_inv {U G x y i R} :
  wf U G -> VExprWF venv_empty U G x -> steps U G x y ->
  Dec U G y i R -> Dec U G x i R.
Proof.
  intros wg tx h d. pose proof (fin_wh_inv wg tx h (dec_fin d)) as f.
  destruct d as [G A e k T p n _ et|G A u T p _ et|
     G P A B T p _ et|G P A B i j R F T p _ a b d c et].
  - eapply gd_neutral; [exact (VRTC_trans h p)|assumption..].
  - eapply gd_sort; [exact (VRTC_trans h p)|assumption..].
  - eapply gd_prop; [exact (VRTC_trans h p)|assumption..].
  - eapply gd_pi; [exact (VRTC_trans h p)|exact f|exact a|exact b|exact d|exact c|exact et].
Qed.

Lemma dec_expand {U G A i R} :
  Dec U G A i R -> wf U G ->
  forall x y, has U G x A -> steps U G x y -> R y -> R x.
Proof.
  intro H. induction H as
    [G A e k T p n f et
    |G A u T p f et
    |G P A B T p f et
    |G P A B i j R F T p f a b d ihd c ihc et];
    intros wg x y hx red hy; apply et in hy; apply et.
  - exact (fin_wh_inv wg (ex_intro _ _ hx) red hy).
  - apply levelAt_iff in hy. destruct hy as [R h]. apply levelAt_iff.
    exists R. exact (dec_wh_inv wg (ex_intro _ _ hx) red h).
  - exact (fin_wh_inv wg (ex_intro _ _ hx) red hy).
  - destruct hy as [nf app]. split; [exact (fin_wh_inv wg (ex_intro _ _ hx) red nf)|].
    intros z tz rz. destruct (VIsDefEq_isType VEnvWF_empty wg hx) as [u hp].
    pose proof (VDF_defeqDF (subject_wh_star pi wg p hp) hx) as hf.
    exact (ihc z tz rz wg _ _ (VDF_appDF hf tz)
                 (VWHRedS_app _ red) (app _ tz rz)).
Qed.

Theorem val_red_inv {U G x y A} :
  wf U G -> has U G x A -> steps U G x y -> Val U G A y -> Val U G A x.
Proof.
  intros w tx h m u R t d. exact (dec_expand d w tx h (m _ _ t d)).
Qed.

End Conversion.
Print Assumptions mem_conv.
Print Assumptions val_red_inv.
