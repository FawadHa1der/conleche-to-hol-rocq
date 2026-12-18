(** Judgmental argument inversion at positive base types. Both the
    universe and the neutral case use the same identity substitution in
    the syntactic world. No assumption of weakening reflection or of
    complete injectivity is made. *)
From LeanPort Require Import PatternConfluence.
From Joint Require StratPositive.
From Joint Require Import StratEndpoints SepSpineCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma mirror_spine W x y :
  Neutral x -> Neutral y -> Mirror W x y ->
  SpineEq (arity W) (target W) x y.
Proof.
  intros nx ny [p [q [hp [hq h]]]].
  assert (n : NWh x x) by exact (conj nx VRTC_rfl).
  assert (m : NWh y y) by exact (conj ny VRTC_rfl).
  now rewrite (nwh_unique n hp), (nwh_unique m hq).
Qed.

Lemma mirror_sort W x y l :
  Headless x -> eqw W x y (VSort l) -> Mirror W x y.
Proof.
  intros n e. pose proof (observe_spines e) as h.
  apply mem_sort in h. apply sortG_iff in h.
  destruct h as [R [_ [_ [_ k]]]]. exact (k n).
Qed.

Lemma mirror_active W x y A :
  Headless A -> Active W A -> eqw W x y A -> Mirror W x y.
Proof.
  intros hn ha he.
  assert (h : decodeG W 0 A (stuckRel W A)).
  { apply gc_stuck; [exact hn|apply ext_refl]. }
  exact (observe_spines he h ha).
Qed.

Theorem base_spine_inversion : BaseSpineInversion.
Proof.
  intros U G x y A u hg hx ha nz [B e] nx ny kind.
  pose (W := {| arity := U; target := G; values := repeat 1 U; site_wf := hg |}).
  pose proof (strat_retype VEnvWF_empty strat_empty_sorts empty_sorted_pi hg hx e) as h.
  apply (@mirror_spine W x y nx ny). destruct kind as [[l hl]|n].
  - subst A. exact (@mirror_sort W x y l (neutral_no_wh nx) h).
  - assert (act : Active W A).
    { exists A,u. split; [exact (conj n VRTC_rfl)|]. split; [exact ha|].
      intro z. apply nz. exact (StratPositive.strat_rank_zero
        (VIsDefEq_sort_r VEnvWF_empty hg ha) z). }
    exact (@mirror_active W x y A (neutral_no_wh n) act h).
Qed.

Print Assumptions mirror_spine.
Print Assumptions mirror_active.
Print Assumptions base_spine_inversion.
