(** Every domain of the actual nested crest, obtained by exact syntax
    stripping and simultaneous substitution under binders. The canonical
    reading may use arbitrary candidate holes, not just the LFP tuple. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics LevelCompare BlockParts
  BlockInstall BlockPositivity OpenTyping HoleMono NestedHoleRelation FreeReplacementReading
  NestedFrameCrest NestedGroupSubstitution NestedSubstitutionReading NestedTelescopeSubstitution NestedSubstitutionDomains TelescopeDomainReading.
Import ListNotations.
Unset Implicit Arguments.
Module NestedFrameDomains.
Import BlockInstallation BlockPositivity OpenTyping.
Section Fields.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Definition sourceFrame ds holes d target base:=
  HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi d target(ds++holes))base.
Lemma image_law:forall ds holes d target base,
  FreeVariableReplacementReading.FreeImageLaw cval env phi(nestKeyMap ds holes)
    (length(ds++holes))d(sourceFrame ds holes d target base)target.
Proof.
  intros ds holes d target base i index;rewrite FreeVariableReplacementReading.keyMap_append.
  destruct(nth_error(ds++holes)i)as[h|]eqn:found;[|apply nth_error_None in found;lia].
  symmetry;unfold sourceFrame,NestedSubstitutionReading.readValues.
  rewrite <-length_map with(f:=fun e=>interp cval env phi target(readAt d e))at 1.
  apply NestedHoleRelation.cons_low;rewrite nth_error_map,found;reflexivity.
Qed.
Hypothesis congruent:forall c psi psi',(forall n,psi n=psi' n)->cval c psi=cval c psi'.
Theorem fields:forall names gnames lps us ds holes e a fs rest d target base,
  NoDup lps->length us=length lps->
  (forall c,In c gnames<->In c names)->length gnames<=length holes->
  hasFvar e=false->bvarBound e=0->
  nestCanonCrest names(map LParam lps)(length ds)e=Some a->nestOcc names 0 0 a=false->
  readAt(length ds+length names)a=InductiveBlocks.mkPis fs rest->
  (forall h,In h(ds++holes)->bvarBound h=0)->
  exists crest actual tail,
    nestCrest gnames us ds holes(instantiateLevels lps us e)=Some crest/\
    InductiveBlocks.stripPis(length fs)(readAt d crest)=Some(actual,tail)/\
    TelescopeDomainReading.Equal(interp cval env phi)(interp cval env(UniverseCompare.substFn phi lps us))
      target(sourceFrame ds(NestedGroupSubstitution.reorder names gnames holes)d target base)actual fs.
Proof.
  intros names gnames lps us ds holes e a fs rest d target base unique levels members count closed bounded canon free reading annotations.
  destruct(NestedSubstitutionReading.canonical_scope _ _ _ _ _ closed bounded canon)as[range bound].
  destruct(NestedTelescopeSubstitution.canonical_fields _ _ _ _ reading)as[raw[tail[strip[fields leaf]]]].
  set(images:=NestedGroupSubstitution.reorder names gnames holes).
  set(sub:=nestKeyMap ds images).
  assert(image_count:length(ds++images)=length ds+length names).
  { unfold images,NestedGroupSubstitution.reorder;rewrite length_app,length_map;reflexivity. }
  assert(image_closed:forall i h,sub i=Some h->bvarBound h=0).
  { intros i h found;apply annotations;unfold sub in found;rewrite FreeVariableReplacementReading.keyMap_append in found.
    apply nth_error_In in found;apply in_app_iff in found as[found|found];apply in_app_iff;[left;exact found|right].
    exact(NestedSubstitutionReading.reorder_member names gnames holes h members count found). }
  exists(NestedTelescopeSubstitution.transformed sub lps us a),
    (NestedTelescopeSubstitution.closedFields d 0(map(NestedTelescopeSubstitution.transformed sub lps us)raw)),
    (closeN d(length fs)(NestedTelescopeSubstitution.transformed sub lps us tail));split.
  - exact(NestedFrameCrest.checked _ _ _ _ _ _ _ _ unique levels members count closed bounded canon free).
  - split.
    + unfold readAt;rewrite NestedTelescopeSubstitution.strip_closed,
        (NestedTelescopeSubstitution.strip_transformed _ _ _ _ strip);reflexivity.
    + rewrite <-fields.
      apply(NestedSubstitutionDomains.base cval env phi congruent sub(length ds+length names)d
        (sourceFrame ds images d target base)target lps us image_closed).
      * rewrite <-image_count;apply image_law.
      * exact(NestedTelescopeSubstitution.strip_scope _ _ _ _ strip _ 0 range ltac:(lia)).
Qed.
End Fields.
End NestedFrameDomains.
Print Assumptions NestedFrameDomains.fields.
