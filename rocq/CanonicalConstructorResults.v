(** Canonical constructor result indices read as the original declared
    index vector. Application replacement and parameter substitution are
    compared syntactically, before any tuple quotient. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall BlockPositivity
  OpenTyping FlatPosMono HoleMono FlatFieldTelescope CtorReturn ReplacementReading ParameterReading ParameterSpines ParameterResultReading
  ReplacementSpines ReplacementDomainReading CrestReading CrestReturnFacts DeclaredCrestReading
  FormerReplacementReading NestedTelescopeSubstitution CanonicalResultArguments.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalConstructorResults.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono ParameterSpines ReplacementSpines WholeApplicationReading.
Section Results.
Context{V:Type}{ST:SetTheory V}.
Variables(cval:Name->(Name->nat)->V)(env:Env)(phi:Name->nat).
Theorem checked:forall names us np nf e crest fields indexHead indices raw leaf name levels rho,
  fvarRange e=0->bvarBound e=0->
  nestCanonCrest names us np e=Some crest->
  readAt(np+length names)crest=InductiveBlocks.mkPis fields(mkAppN(EBVar indexHead)indices)->length fields=nf->
  InductiveBlocks.stripPis(np+nf)e=Some(raw,leaf)->getAppFn leaf=EConst name levels->
  ImageLaw cval env phi(nestCanonSub names us np)0 np(np+length names)rho->
  forall xs base,length xs=nf->
  map(interp cval env phi(HoleMonotonicity.consList xs rho))indices=
  map(interp cval env phi(HoleMonotonicity.consList xs
    (HoleMonotonicity.consList(placeholderValues(np+length names)0 np rho)base)))
    (skipn np(getAppArgs leaf)).
Proof.
  intros names us np nf e crest fields indexHead indices raw leaf name levels rho free bounded canon reading fieldCount strip head images xs base size.
  pose proof canon as execution;unfold nestCanonCrest in execution.
  destruct(instPisWith(nestPhs np)e)as[result|]eqn:instantiated;try discriminate;inversion execution;subst crest.
  assert(count:length(nestPhs np)=np)by(unfold nestPhs;rewrite length_map,length_seq;reflexivity).
  destruct(instPisWith_strip(nestPhs np)e result nf raw leaf ltac:(rewrite count;exact strip)instantiated)as[gs specialized].
  pose proof(NestedTelescopeSubstitution.strip_closed nf
    (replaceApps(nestCanonSub names us np)0 np result)(np+length names)0)as stripClosed.
  fold(readAt(np+length names)(replaceApps(nestCanonSub names us np)0 np result))in stripClosed.
  rewrite reading,<-fieldCount,NestedTelescopeSubstitution.strip_mkPis,fieldCount,
    (CrestReturnFacts.stripPis_replaceApps _ _ _ _ specialized)in stripClosed.
  cbn[option_map fst snd]in stripClosed;injection stripClosed as fieldsEq tailEq.
  assert(subHead:getAppFn(substParams leaf(nestPhs np)nf)=EConst name levels).
  { rewrite <-(mkAppN_getApp leaf)at 1;rewrite substParams_apps,head,substParams_const,getAppFn_apps;reflexivity. }
  assert(closedHead:getAppFn(closeN(np+length names)nf
    (replaceApps(nestCanonSub names us np)0 np(substParams leaf(nestPhs np)nf)))=EBVar indexHead).
  { rewrite <-tailEq,getAppFn_apps;reflexivity. }
  pose proof(proj2(CanonicalResultArguments.replaced _ _ _ subHead(nestCanonSub names us np)0 np(np+length names)nf indexHead
    (CanonicalResultArguments.canon_image names us np)closedHead))as indexSyntax.
  rewrite <-tailEq,getAppArgs_apps in indexSyntax;cbn[getAppArgs List.app]in indexSyntax.
  rewrite(ParameterResultReading.substituted_args _ _ _ head),skipn_map,map_map in indexSyntax.
  rewrite indexSyntax,map_map.
  apply map_ext_in;intros a member.
  rewrite(WholeApplicationReading.replaceApps_read cval env phi(nestCanonSub names us np)0 np(np+length names)rho
    ltac:(intros c ls h found;exact(proj1(ConstructorCrestReading.canonSub_bounds _ _ _ _ _ _ found)))images
    (substParams a(nestPhs np)nf)nf(HoleMonotonicity.consList xs rho)
    ltac:(rewrite <-size;apply ReplacementDomainReading.shift_consList)).
  assert(argsScope:forall a,In a(nestPhs np)->Scoped(np+length names)a).
  { apply ConstructorCrestReading.nestPhs_scoped;lia. }
  destruct(ParameterTelescopeReading.stripPis_bounds _ _ _ _ strip 0 0 ltac:(lia)ltac:(lia))as[leafFree leafBound].
  assert(inArgs:In a(getAppArgs leaf)).
  { rewrite <-(firstn_skipn np(getAppArgs leaf));apply in_or_app;right;exact member. }
  destruct(ParameterResultReading.args_bounds leaf 0(np+nf)leafFree ltac:(lia)a inArgs)as[af ab].
  rewrite(ParameterResultReading.substituted_result cval env phi(nestPhs np)a nf(np+length names)argsScope
    ltac:(lia)ltac:(rewrite count;lia)xs rho size),DeclaredConstructorReading.closeN_no_free by lia.
  rewrite DeclaredConstructorReading.nestPhs_values,!FlatFieldTelescope.consList_append.
  apply(DeclaredConstructorReading.interp_range_ext cval env phi a(np+nf)ab);intros i bound.
  apply ConstructorReturnReading.consList_low;rewrite length_app,FormerReplacementReading.placeholderValues_seq,length_map,length_seq;lia.
Qed.
End Results.
End CanonicalConstructorResults.
Print Assumptions CanonicalConstructorResults.checked.
