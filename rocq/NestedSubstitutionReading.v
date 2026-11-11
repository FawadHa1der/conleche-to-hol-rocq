(** Reading the exact frame substitution at arbitrary candidate holes.
    The source valuation is built from the actual parameter and reordered
    hole readings, with an arbitrary base above those positions. No hole
    is equated to the actual least fixed point in this theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts BlockInstall BlockPositivity
  OpenTyping OpenSyntaxFacts HoleMono NestedHoleRelation CrestReading FreeReplacementReading
  SourcePreservingLevels NestedFrameCrest NestedGroupSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module NestedSubstitutionReading.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma close_levels:forall e ks us d k,
  closeN d k(instantiateLevels ks us e)=instantiateLevels ks us(closeN d k e).
Proof.
  induction e;intros;cbn[closeN instantiateLevels];try reflexivity;
    try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity.
Qed.
Lemma bounded_levels:forall e ks us,bvarBound(instantiateLevels ks us e)=bvarBound e.
Proof.
  induction e;intros;cbn[instantiateLevels bvarBound];try reflexivity;
    try rewrite IHe;try rewrite IHe1,IHe2;try rewrite IHe3;reflexivity.
Qed.
Lemma canonical_scope:forall names us np e a,hasFvar e=false->bvarBound e=0->
  nestCanonCrest names us np e=Some a->fvarRange a<=np+length names/\bvarBound a=0.
Proof.
  intros names us np e a closed bounded run;unfold nestCanonCrest in run.
  destruct(instPisWith(nestPhs np)e)as[tail|]eqn:opened;try discriminate;inversion run;subst a.
  destruct(ConstructorCrestReading.instPisWith_scoped _ _ _(np+length names)
    (ConstructorCrestReading.nestPhs_scoped np(np+length names)ltac:(lia))
    ltac:(rewrite(NestedFrameCrest.closed_range e closed);lia)bounded opened)as[range bound].
  split.
  - apply ConstructorCrestReading.replaceApps_fvarRange;[|exact range].
    intros c vs h hit;exact(proj2(ConstructorCrestReading.canonSub_bounds _ _ _ _ _ _ hit)).
  - pose proof(ConstructorCrestReading.replaceApps_bvarBound(nestCanonSub names us np)0 np
      (fun c vs h hit=>proj1(ConstructorCrestReading.canonSub_bounds _ _ _ _ _ _ hit))tail);lia.
Qed.
Lemma reorder_member:forall names gnames holes h,
  (forall c,In c gnames<->In c names)->length gnames<=length holes->
  In h(NestedGroupSubstitution.reorder names gnames holes)->In h holes.
Proof.
  intros names gnames holes h members count member;apply in_map_iff in member as[c[<- inside]].
  destruct(NestedGroupSubstitution.find_exists gnames c(proj2(members c)inside))as[j found].
  unfold NestedGroupSubstitution.holeImage;rewrite found;apply nth_In.
  pose proof(InductiveBlocks.findNameIdx_sound gnames c j found)as selected.
  assert(j<length gnames)by(apply nth_error_Some;rewrite selected;discriminate);lia.
Qed.
Section Reading.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition readValues d rho es:=map(fun e=>interp cval env phi rho(readAt d e))es.
Theorem images:forall ds holes d target base e,
  (forall h,In h(ds++holes)->bvarBound h=0)->fvarRange e<=length(ds++holes)->bvarBound e=0->
  interp cval env phi target(readAt d(replaceFVars(nestKeyMap ds holes)e))=
  interp cval env phi(HoleMonotonicity.consList(readValues d target(ds++holes))base)(readAt(length(ds++holes))e).
Proof.
  intros ds holes d target base e closed range bound;apply FreeVariableReplacementReading.replaceFVars_readAt;[| |exact range|exact bound].
  - intros i h found;apply closed;apply(nth_error_In(ds++holes)i);rewrite <-FreeVariableReplacementReading.keyMap_append;exact found.
  - intros i index;rewrite FreeVariableReplacementReading.keyMap_append.
    destruct(nth_error(ds++holes)i)as[h|]eqn:found;[|apply nth_error_None in found;lia].
    symmetry;unfold readValues;rewrite <-length_map with(f:=fun e=>interp cval env phi target(readAt d e))at 1.
    apply NestedHoleRelation.cons_low;rewrite nth_error_map,found;reflexivity.
Qed.
Hypothesis congruent:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Theorem value:forall names gnames lps us ds holes e a d target base,
  NoDup lps->length us=length lps->
  (forall c,In c gnames<->In c names)->length gnames<=length holes->
  hasFvar e=false->bvarBound e=0->
  nestCanonCrest names(map LParam lps)(length ds)e=Some a->nestOcc names 0 0 a=false->
  (forall h,In h(ds++holes)->bvarBound h=0)->
  exists crest,nestCrest gnames us ds holes(instantiateLevels lps us e)=Some crest/\
    interp cval env phi target(readAt d crest)=
    interp cval env(UniverseCompare.substFn phi lps us)
      (HoleMonotonicity.consList(readValues d target(ds++NestedGroupSubstitution.reorder names gnames holes))base)
      (readAt(length ds+length names)a).
Proof.
  intros names gnames lps us ds holes e a d target base unique levels members count closed bounded canon free annotations.
  eexists;split;[exact(NestedFrameCrest.checked _ _ _ _ _ _ _ _ unique levels members count closed bounded canon free)|].
  destruct(canonical_scope _ _ _ _ _ closed bounded canon)as[range bound].
  rewrite(images ds(NestedGroupSubstitution.reorder names gnames holes)d target base _).
  - unfold readAt;rewrite close_levels,SourcePreservingLevels.value by exact congruent.
    unfold NestedGroupSubstitution.reorder;rewrite length_app,length_map;reflexivity.
  - intros h member;apply annotations;apply in_app_iff in member as[member|member];apply in_app_iff;[left;exact member|right].
    exact(reorder_member names gnames holes h members count member).
  - rewrite NestedFrameCrest.levels_range;unfold NestedGroupSubstitution.reorder;rewrite length_app,length_map;exact range.
  - rewrite bounded_levels;exact bound.
Qed.
End Reading.
End NestedSubstitutionReading.
Print Assumptions NestedSubstitutionReading.value.
