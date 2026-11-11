(** The actual nested-frame constructor crest is the recorded canonical
    crest at the requested universes, with parameters and name-reordered
    holes substituted. Both replacements are the executable source ones. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity
  OpenSyntaxFacts CrestReading SourceConstructorResidual NestedSubstitutionSyntax
  NestedCanonicalLevels NestedGroupSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrameCrest.
Import BlockInstallation BlockPositivity.
Lemma levels_range:forall e ks us,fvarRange(instantiateLevels ks us e)=fvarRange e.
Proof.
  induction e;intros;cbn[instantiateLevels fvarRange];try reflexivity;
    try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity.
Qed.
Lemma closed_range:forall e,hasFvar e=false->fvarRange e=0.
Proof.
  induction e;intro closed;cbn[hasFvar fvarRange]in *;try reflexivity;try discriminate;
    repeat rewrite orb_false_iff in closed;repeat match type of closed with _ /\ _=>destruct closed as[closed ?]end;
    repeat match goal with h:_ /\ _|-_=>destruct h end;
    try rewrite IHe by assumption;try rewrite IHe1,IHe2 by assumption;try rewrite IHe3 by assumption;reflexivity.
Qed.
Theorem crest:forall names gnames lps us ds holes e a,
  map(UniverseCompare.subst lps us)(map LParam lps)=us->
  (forall c,In c gnames<->In c names)->length gnames<=length holes->
  hasFvar e=false->bvarBound e=0->
  nestCanonCrest names(map LParam lps)(length ds)e=Some a->nestOcc names 0 0 a=false->
  nestCrest gnames us ds holes(instantiateLevels lps us e)=
    Some(replaceFVars(nestKeyMap ds(NestedGroupSubstitution.reorder names gnames holes))
      (instantiateLevels lps us a)).
Proof.
  intros names gnames lps us ds holes e a levels members count closed bounded canon free.
  unfold nestCanonCrest in canon;destruct(instPisWith(nestPhs(length ds))e)as[tail|]eqn:opened;try discriminate.
  inversion canon;subst a.
  assert(scoped:fvarRange tail<=length ds).
  { exact(proj1(ConstructorCrestReading.instPisWith_scoped _ _ _ (length ds)
      (ConstructorCrestReading.nestPhs_scoped _ _ (Nat.le_refl _))
      ltac:(rewrite(closed_range e closed);lia)bounded opened)). }
  unfold nestCrest,nestCanonCrest;rewrite(NestedSubstitutionSyntax.levels_canonical_open _ _ _ opened lps us).
  cbn[option_map];rewrite(NestedGroupSubstitution.replacement names gnames us ds holes members count _ ltac:(rewrite levels_range;exact scoped)).
  rewrite(NestedCanonicalLevels.replacement names lps us(length ds)levels tail free);reflexivity.
Qed.
Theorem checked:forall names gnames lps us ds holes e a,
  NoDup lps->length us=length lps->
  (forall c,In c gnames<->In c names)->length gnames<=length holes->
  hasFvar e=false->bvarBound e=0->
  nestCanonCrest names(map LParam lps)(length ds)e=Some a->nestOcc names 0 0 a=false->
  nestCrest gnames us ds holes(instantiateLevels lps us e)=
    Some(replaceFVars(nestKeyMap ds(NestedGroupSubstitution.reorder names gnames holes))
      (instantiateLevels lps us a)).
Proof.
  intros names gnames lps us ds holes e a unique count;apply crest;
    exact(SourceConstructorResidual.level_arguments lps us unique count).
Qed.
End NestedFrameCrest.
Print Assumptions NestedFrameCrest.checked.
