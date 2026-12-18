(** Weak-head product exposure in the empty environment. The sole
    possible heads in the PER of type codes are atom, sort and product.
    The refined tag in NestPoint rules out the first two when the type
    is convertible to a product. Recover the source product by NestHeads.
    Neither weakening reflection nor product cancellation is assumed. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import StratWhnf NestNeutral NestHeads.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma pi_expose {U G A B T b} :
  VHasTypeStrong venv_empty U G (VForallE A B) T b ->
  forall e, VIsDefEq venv_empty U G e (VForallE A B) T ->
  exists u, VIsDefEq venv_empty U G e (VForallE A B) (VSort u).
Proof.
  intro ty. remember (VForallE A B) as x eqn:h in ty.
  induction ty; try discriminate; intros e0 eq.
  - eexists. exact eq.
  - exact (IHty h _ eq).
  - exact (IHty3 h _ (VDF_defeqDF (VDF_symm (VIsDefEqStrong_defeq H0)) eq)).
Qed.

Lemma tag_pi_forces {ls k t A B} :
  univ ls k t (VForallE A B) -> exists X Y, Wh t (HPi X Y).
Proof.
  rewrite univ_iff. intros [R [c [_ [_ tag_eq]]]].
  destruct c as [t u R w _|t u R w _ _ _|t X Y R w _ _|t X Y i j R F T w _ _ _ _ _].
  - exfalso. exact (tag_atom_not_pi w (wh_pi A B) tag_eq).
  - destruct (proj1 (tag_eq (Some (vlevel_eval ls u)))) as [v [wv _]].
    + exists u. auto.
    + inversion wv.
  - now exists X, Y.
  - now exists X, Y.
Qed.

Theorem subject_pi {U G e A B} :
  VCtxWF venv_empty U G ->
  VIsDefEqU venv_empty U G e (VForallE A B) ->
  exists X Y, VWHRedS venv_empty U vpat_empty G e (VForallE X Y).
Proof.
  intros wg [T h].
  destruct (pi_expose (proj2 (VIsDefEqStrong_hasType' (VIsDefEq_strong VEnvWF_empty wg h))) h)
    as [u eq].
  destruct (strat_points [] wg) as [s [ps env]].
  pose proof (valid_type (sound_strong (VIsDefEq_strong VEnvWF_empty wg eq)) env)
    as dom.
  cbn [vsubst] in dom. destruct (tag_pi_forces dom) as [X [Y w]].
  destruct (recover_head ps (VIsDefEq_refl_l h) wg w) as [t [r [_ [A' [B' [-> _]]]]]].
  now exists A', B'.
Qed.

Corollary neutral_disjoint_pi {U G e A B} :
  VCtxWF venv_empty U G -> Neutral e ->
  ~ VIsDefEqU venv_empty U G e (VForallE A B).
Proof.
  intros wg ne h. destruct (subject_pi wg h) as [X [Y r]].
  pose proof (VWHNF_whRedS (@neutral_normal U G e ne) r) as eq.
  subst e. inversion ne.
Qed.

Print Assumptions pi_expose.
Print Assumptions tag_pi_forces.
Print Assumptions subject_pi.
Print Assumptions neutral_disjoint_pi.
