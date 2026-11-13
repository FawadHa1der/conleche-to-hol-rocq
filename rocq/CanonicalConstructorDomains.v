(** Raw constructor domains and their canonical placeholder domains agree
    one binder at a time. The application replacement law is explicit;
    the stored-family wrapper derives it from the installed former values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono ReplacementReading SpecializedTelescopeDomains SpecializedTelescopeReading
  ReplacementDomainReading ConstructorFieldDomains NormalTelescopeDomains CrestReading CrestReturnFacts
  DeclaredCrestReading ParameterReading FormerReplacementReading CanonicalTelescopeShape NestedTelescopeSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalConstructorDomains.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono SpecializedTelescopeDomains.
Section Domains.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem checked:forall names us np e crest fields tail rho,
  fvarRange e=0->bvarBound e=0->
  nestCanonCrest names us np e=Some crest->
  readAt(np+length names)crest=InductiveBlocks.mkPis fields tail->
  WholeApplicationReading.ImageLaw cval env phi(nestCanonSub names us np)0 np(np+length names)rho->
  exists params body raw leaf,
    InductiveBlocks.stripPis np e=Some(params,body) /\
    InductiveBlocks.stripPis(length fields)body=Some(raw,leaf) /\
    forall base xs,
      HoleMonotonicity.SpineFit cval env phi
        (HoleMonotonicity.consList(WholeApplicationReading.placeholderValues(np+length names)0 np rho)base)raw xs <->
      HoleMonotonicity.SpineFit cval env phi rho fields xs.
Proof.
  intros names us np e crest fields tail rho free bounded canon reading images.
  destruct(CanonicalTelescopeShape.checked _ _ _ _ _ _ _ _ canon reading)
    as[params[body[raw[leaf[paramStrip fieldStrip]]]]].
  pose proof canon as execution;unfold nestCanonCrest in execution.
  destruct(instPisWith(nestPhs np)e)as[result|]eqn:instantiated;try discriminate;inversion execution;subst crest.
  assert(count:length(nestPhs np)=np)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  destruct(specialized_strip(nestPhs np)e result params body(length fields)raw leaf
    ltac:(rewrite count;exact paramStrip)fieldStrip instantiated)as[gs[z specialized]].
  pose proof(NestedTelescopeSubstitution.strip_closed(length fields)
    (replaceApps(nestCanonSub names us np)0 np result)(np+length names)0)as stripClosed.
  fold(readAt(np+length names)(replaceApps(nestCanonSub names us np)0 np result))in stripClosed.
  rewrite reading,NestedTelescopeSubstitution.strip_mkPis,
    (CrestReturnFacts.stripPis_replaceApps _ _ _ _ specialized)in stripClosed.
  cbn[option_map fst snd]in stripClosed;injection stripClosed as fieldsEq tailEq.
  assert(fieldReading:SpecializedTelescopeReading.Reads cval env phi rho rho
    (closeFields(np+length names)0 gs)fields).
  { replace fields with(closeFields(np+length names)0(map(replaceApps(nestCanonSub names us np)0 np)gs)).
    - exact(ReplacementDomainReading.apps_domains cval env phi gs(np+length names)0
        (nestCanonSub names us np)0 np rho
        ltac:(intros c levels h found;exact(proj1(ConstructorCrestReading.canonSub_bounds _ _ _ _ _ _ found)))images[]eq_refl).
  }
  assert(argsScope:forall a,In a(nestPhs np)->Scoped(np+length names)a).
  { apply ConstructorCrestReading.nestPhs_scoped;lia. }
  destruct(ParameterTelescopeReading.stripPis_bounds _ _ _ _ paramStrip 0 0 ltac:(lia)ltac:(lia))as[bodyFree bodyBound].
  assert(rawScope:RawScoped 0 np raw)by(apply(strip_scoped _ _ _ _ fieldStrip);lia).
  exists params,body,raw,leaf;split;[exact paramStrip|split;[exact fieldStrip|]].
  intros base xs.
  rewrite <-(NormalTelescopeDomains.fit_transfer cval env phi _ _ _ _
    (ConstructorFieldDomains.strong_typed cval env phi _ _ _ _ fieldReading)xs).
  rewrite(specialized_fit cval env phi(nestPhs np)e result params body(length fields)raw leaf gs z(np+length names)
    argsScope ltac:(split;lia)ltac:(rewrite count;exact paramStrip)fieldStrip instantiated specialized rho xs),count,
    closeFields_no_free by exact rawScope.
  rewrite DeclaredConstructorReading.nestPhs_values.
  apply(bounded_fit_base cval env phi raw np rawScope).
  rewrite FormerReplacementReading.placeholderValues_seq,length_map,length_seq;reflexivity.
Qed.
End Domains.
End CanonicalConstructorDomains.
Print Assumptions CanonicalConstructorDomains.checked.
