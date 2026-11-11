(** Complete syntactic call walk from executed class-field and K53
    checks. The actual IH opening supplies the progressive telescope;
    its leaf's member/frame/container prefix is retained exactly, and
    only the checked index positions are compared syntactically. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatPosMono U4Slots SourceFrame NestedPosDeriv NestedFieldLeaf RestoredTelescopeSyntax RestoredRecursivePath
  CallSubstitutionSyntax CheckedCallTie NestedCallOpening CheckedOpenedCall CallLeafReadback CallIndexSplit CallParameterOpening.
Import ListNotations.
Unset Implicit Arguments.
Module CallWalkSyntax.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck FlatPositivityMono
  RestoredTelescopeSyntax CallSubstitutionSyntax.
Definition image ctx prog fvs i vs:=imagesAfter
  (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))(hiAt ctx(length prog)+i)vs.
Theorem checked:forall ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees,
  (forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env dep e=ret nf->SourceFrame.Frame dep nf)->
  InductiveBlocks.memberNames p=ctxNames ctx->
  ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog))nds->Scoped(hiAt ctx(length prog)+length nds)cur->
  ClosedImages(nestHoleImg ctx prog)->length fvs=length nds->
  (forall x,In x fvs->exists n ty,x=EFVar n ty)->nth_error nds i=Some nd->
  NestedPositivity.PosD ops env ctx(NestedPositivity.field prog(hiAt ctx(length prog)+i)0 e kind nd)trees->
  SourceFrame.Frame(hiAt ctx(length prog)+i)e->forall fields field,
  targetPiDomsWith fvs(replaceFVars(nestHoleImg ctx prog)(closeTelescope nds(hiAt ctx(length prog))cur))=Some fields->
  nth_error fields i=Some field->targetK53 ops env p tys mc tele major field=ret true->forall g c D vs indices targetVars target,
  nth c(genClasses g)defaultMajor=mc->ihParts g c(length tele)field D=Some(vs,indices)->
  openPisAtFvars(length tele)(InductiveBlocks.mkPis tele major)D=Some(targetVars,target)->
  exists ds leaf n us targetLevels pre raw,
    NestedFieldLeaf.Path ctx prog(hiAt ctx(length prog)+i)nd ds leaf /\
    SourceFrame.Frame(hiAt ctx(length prog)+i+length ds)leaf /\
    NestedFieldLeaf.Leaf ctx prog leaf trees /\
    CallLeafReadback.Origin ctx prog leaf n us pre /\
    length tele=length ds /\length vs=length ds /\
    vs=RestoredRecursivePath.restoredVars
      (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))(hiAt ctx(length prog)+i)D ds /\
    (forall j a w,nth_error ds j=Some a->nth_error(map fvarTypeD vs)j=Some w->
      ErasedEq w(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)a)) /\
    getAppFn target=EConst n targetLevels /\
    length pre+length(getAppArgs leaf)=length(getAppArgs target) /\
    indices=skipn(majorNumParams mc)(pre++map(replaceFVars(image ctx prog fvs i vs))(getAppArgs leaf)) /\
    map eraseFVarTys indices=map eraseFVarTys(skipn(majorNumParams mc)(getAppArgs target)) /\
    (forall j a w,majorNumParams mc<=length pre+j->nth_error(getAppArgs leaf)j=Some a->
      nth_error(getAppArgs target)(length pre+j)=Some w->
      ErasedEq w(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)a)) /\
    getAppFn raw=EConst n us /\
    targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
      (firstn(majorNumParams mc)(getAppArgs raw))=ret true /\
    targetClassMatch ops env p tys(majorOpeners mc)(majorLevels mc)(majorArgs mc)us
      (firstn(majorNumParams mc)(pre++map(replaceFVars(image ctx prog fvs i vs))(getAppArgs leaf)))=ret true.
Proof.
  intros ops env p tys mc tele major ctx prog nds cur fvs i nd e kind trees normal names scopes scoped closed count vars selected deriv framed fields field restored chosen accepted g c D vs indices targetVars target cls parts targetOpened.
  destruct(NestedCallOpening.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ normal names scopes scoped closed count vars selected deriv framed
    fields field restored chosen accepted g c D vs indices parts)
    as[ds[leaf[path[leafscope[leafkind[occurs[lengthTele[lengthVs[varsShape[domains[indexShape leafTie]]]]]]]]]]].
  destruct(CallLeafReadback.arguments ctx prog(image ctx prog fvs i vs)leaf trees
    (CallLeafReadback.staged ctx prog fvs i vs)leafkind occurs)as[n[us[pre[origin[head arguments]]]]].
  assert(opened:openPisAtFvars(length tele)field D=Some(vs,replaceFVars(image ctx prog fvs i vs)leaf)).
  { rewrite(NestedCallOpening.restored_field _ _ _ _ _ _ _ _ _ scopes scoped closed count vars selected restored chosen),lengthTele.
    rewrite(NestedCallOpening.opened _ _ _ _ _ _ path).
    - rewrite <-varsShape;reflexivity.
    - split;[apply SourceFrame.wscoped_range;exact(proj1 leafscope)|exact(proj1(proj2 leafscope))].
    - apply NestedCallOpening.images_closed;[exact closed|apply CheckedCallTie.fvars_closed;intros x inside;apply vars;rewrite <-(firstn_skipn i fvs);apply in_or_app;left;exact inside]. }
  destruct(CheckedOpenedCall.checked _ _ _ _ _ _ _ _ accepted D vs _ targetVars target opened targetOpened)
    as[raw[n'[us'[lvls[head'[targethead[arity[indexEq[rawhead matched]]]]]]]]].
  rewrite head in head';injection head' as nameEq levelEq;subst n' us'.
  change(indices=skipn(majorNumParams(nth c(genClasses g)defaultMajor))(getAppArgs(replaceFVars(image ctx prog fvs i vs)leaf)))in indexShape.
  rewrite cls,arguments in indexShape;rewrite arguments in arity,indexEq.
  rewrite length_app,length_map in arity.
  destruct(CallParameterOpening.checked _ _ _ _ _ _ _ _ accepted D vs _ opened)
    as[n0[us0[lvls0[head0[majorhead0 matchOpened]]]]].
  rewrite head in head0;injection head0 as name0 levels0;subst n0 us0.
  rewrite arguments in matchOpened.
  exists ds,leaf,n,us,lvls,pre,raw.
  split;[exact path|split;[exact leafscope|split;[exact leafkind|split;[exact origin|]]]].
  split;[exact lengthTele|split;[exact lengthVs|split;[exact varsShape|split;[exact domains|]]]].
  split;[exact targethead|split;[exact arity|split;[exact indexShape|split;[rewrite indexShape;exact indexEq|split]]]].
  - intros j a w after left right;rewrite varsShape in indexEq.
    eapply(CallIndexSplit.argument ctx prog fvs i D ds leaf).
    + rewrite count;apply Nat.lt_le_incl;apply nth_error_Some;rewrite selected;discriminate.
    + apply SourceFrame.wscoped_range;exact(proj1 leafscope).
    + exact indexEq.
    + exact after.
    + exact left.
    + exact right.
  - split;[exact rawhead|split;assumption].
Qed.
End CallWalkSyntax.
Print Assumptions CallWalkSyntax.checked.
