(** Cancellation of a variable at the head of a type-valued application.

    The necessity proof below uses the pinned confluence theorem only
    under its full PatternParamsFor hypothesis (including injectivity).
    This dependency will occur only in the forward direction of the
    equivalence in StratGeneric. The converse will instead use formation. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_pattern_neutral p i x ls m :
  ~ VPatternMatches p (VApp (VBVar i) x) ls m.
Proof.
  destruct p as [c |f a |f]; simpl.
  - tauto.
  - intros [h _]. exact (VPatternMatches_not_bvar f _ _ _ h).
  - intros [_ h]. exact (VPatternMatches_not_bvar f _ _ _ h).
Qed.

Lemma strat_neutral_step E U pat G i x e :
  VParRedT E U pat G (VApp (VBVar i) x) e ->
  exists y, e = VApp (VBVar i) y /\ VParRedT E U pat G x y.
Proof.
  intros h. inversion h as [| | |G0 f f' x' y hf hx | | | |G0 p r a ls m m' hp hm]; subst.
  - inversion hf as [| | | | | | |G0 p r a ls m m' hp hm]; subst.
    + exists y. auto.
    + exfalso. exact (VPatternMatches_not_bvar p _ _ _ hm).
  - exfalso. exact (strat_pattern_neutral hm).
Qed.

Lemma strat_neutral_steps E U pat G i x e :
  VParRedTS E U pat G (VApp (VBVar i) x) e ->
  exists y, e = VApp (VBVar i) y /\ VParRedTS E U pat G x y.
Proof.
  intros h. induction h as [|y z _ ih step].
  - exists x. split; [reflexivity |exact VRTC_rfl].
  - destruct ih as [y' [-> steps]].
    destruct (strat_neutral_step step) as [z' [-> last]].
    exists z'. split; [reflexivity |exact (VRTC_tail steps last)].
Qed.

Lemma strat_types_not_proofs E U G e u P :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  VHasType E U G e (VSort u) -> VHasType E U G e P ->
  VHasType E U G P (VSort VLZero) -> False.
Proof.
  intros wf inj wg ht hp hP.
  pose proof (VIsDefEq_uniqU wf inj wg hp ht) as eq.
  pose proof (VHasType_defeqU_l wf inj wg eq hP) as zero.
  pose proof (VHasType_sort E U G u (VIsDefEq_sort_inv_l zero)) as succ.
  pose proof (defeq_sort_inv inj wg (VIsDefEq_uniqU wf inj wg succ zero) []) as h.
  discriminate h.
Qed.

Lemma strat_neutral_normal E U G i x y u :
  VEnvWF E -> DefEqInjectivity E -> VCtxWF E U G ->
  VHasType E U G (VApp (VBVar i) x) (VSort u) ->
  VNormalEq E U G (VApp (VBVar i) x) (VApp (VBVar i) y) ->
  VIsDefEqU E U G x y.
Proof.
  intros wf inj wg ht h.
  inversion h as [| | |G0 f f' a a' A B hf hf' ha ha' ef ea | | | | |G0 P p p' hP hp hp']; subst.
  - destruct (VHasType_app_inv wf wg ht) as [C [D [_ ha]]]. now exists C.
  - exact (VNormalEq_defeq wf inj wg ea).
  - exfalso. exact (strat_types_not_proofs wf inj wg ht hp hP).
Qed.

Theorem strat_neutral_argument E U pat G i x y u :
  PatternParamsFor E pat -> VCtxWF E U G ->
  VIsDefEq E U G (VApp (VBVar i) x) (VApp (VBVar i) y) (VSort u) ->
  VIsDefEqU E U G x y.
Proof.
  intros pp wg h.
  pose proof (pp_wf pp) as wf.
  pose proof (pp_inj pp) as inj.
  destruct (VIsDefEq_church_rosser pp wg h)
    as [_ [_ [p [q [left [right middle]]]]]].
  destruct (strat_neutral_steps left) as [x' [-> xx']].
  destruct (strat_neutral_steps right) as [y' [-> yy']].
  pose proof (VParRedTS_hasType pp wg left (VIsDefEq_refl_l h)) as ht.
  pose proof (strat_neutral_normal wf inj wg ht middle) as mid.
  destruct (VHasType_app_inv wf wg (VIsDefEq_refl_l h)) as [A [B [_ hx]]].
  destruct (VHasType_app_inv wf wg (VIsDefEq_refl_r h)) as [A' [B' [_ hy]]].
  exact (VIsDefEqU_trans wf inj wg (ex_intro _ _ (VParRedTS_defeq pp wg xx' hx))
    (VIsDefEqU_trans wf inj wg mid
      (ex_intro _ _ (VDF_symm (VParRedTS_defeq pp wg yy' hy))))).
Qed.

Print Assumptions strat_neutral_steps.
Print Assumptions strat_types_not_proofs.
Print Assumptions strat_neutral_argument.
