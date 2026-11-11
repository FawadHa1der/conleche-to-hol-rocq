(** Generated member and ancestor calls land in the admitted owner.
    Actual restored domains and indices supply the field application;
    actual stored index membership excludes the off-index alternative. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberHole SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleValue SourceNodeStackSuffix SourceNodeHoleIndexArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings StoredFormerSignature HoleSpineLanding StoredHoleLanding Tuple StoredGroupCoordinates SourceNodeLanding StoredIndexExtension TupleTower SourceNodeIndexLanding SourceCallLeafReading SourceFieldCallCore
  BlockInstall FlatTeleAcc RestoredTelescopeSyntax RestoredRecursivePath.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedHoleLanding.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping RestoredTelescopeSyntax.
Section Top.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Variables(ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis own_recorded:In own blocks.
Hypothesis names:StoredLfpDatum.names own=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members own.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members own->
  Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Hypothesis count:ctxNumParams ctx<=length xs.
Hypothesis stored_count:length(StoredLfpDatum.params own phi)=ctxNumParams ctx.
Hypothesis own_fit:StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs).
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis parents:SourceNodeOwners.ParentPtrs ns par.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis fits:forall t,In t ns->StoredLfpDatum.ParameterSat C M H
  (SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
  (LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
  (SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Hypothesis contexts:forall t,In t ns->SourceNodeContextMotive.Node cval env phi ctx root trueVal t.
Local Abbreviation datum:=(SourceNodeAdmissible.datum env own blocks ns).
Local Abbreviation psi:=(SourceNodeAdmissible.levels env ns phi).
Local Abbreviation frame:=(SourceNodeAdmissible.frame C M H cval env ctx ns phi base xs).
Local Abbreviation Adm:=(SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Variable G:nat->nat->V->V->Prop.
Theorem member:forall owner prog sigma,Val owner G prog sigma->
  forall i rp fvs fs leaf ds m ty,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->m<length(ctxNames ctx)->
  getAppFn leaf=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs leaf)=nth m(ctxNumIndices ctx)0->
  length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0->
  (forall a,In a(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->forall pre,
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))in
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi 0 m is)
    (StoredLfpDatum.indices C M H own phi(frame 0)m)->
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs 0 m is /\
  G 0 m(SourceNodeAdmissible.point C M env own blocks ns phi 0 m is)(SpineModel.apps(nth i fs(P.pt C M))ys).
Proof.
  intros owner prog sigma admitted i rp fvs fs leaf ds m ty before fieldBefore scope bound head arity index_arity free
    f vs image result ys fit pre is inside.
  assert(hole_bound:ctxNumParams ctx+m<hiAt ctx(length prog))by(unfold hiAt;lia).
  destruct(SourceCallLeafReading.generated_hole C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ds
    (ctxNumParams ctx+m)ty before fieldBefore scope hole_bound head free result ys fit pre)as[size element].
  change(length is=length(getAppArgs leaf))in size.
  change(P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (SpineModel.apps(sigma(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is))in element.
  eapply SourceNodeIndexLanding.member;try eassumption;lia.
Qed.
Theorem nested:forall owner prog sigma,SourceNodeReadback.ClosedStack prog->Val owner G prog sigma->
  forall i rp fvs fs leaf ds v ty h,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  nth_error(rev prog)v=Some h->getAppFn leaf=EFVar(hiAt ctx v)ty->
  length(getAppArgs leaf)+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
  SourceNodeAdmissible.component env own blocks ns(owner v)(keyName(holeKey h))<StoredLfpDatum.width(datum(owner v))->
  (forall a,In a(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->forall pre,
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))in
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi(owner v)
    (SourceNodeAdmissible.component env own blocks ns(owner v)(keyName(holeKey h)))is)
    (StoredLfpDatum.indices C M H(datum(owner v))(psi(owner v))(frame(owner v))
      (SourceNodeAdmissible.component env own blocks ns(owner v)(keyName(holeKey h))))->
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs(owner v)
    (SourceNodeAdmissible.component env own blocks ns(owner v)(keyName(holeKey h)))is /\
  G(owner v)(SourceNodeAdmissible.component env own blocks ns(owner v)(keyName(holeKey h)))
    (SourceNodeAdmissible.point C M env own blocks ns phi(owner v)(SourceNodeAdmissible.component env own blocks ns(owner v)(keyName(holeKey h)))is)
    (SpineModel.apps(nth i fs(P.pt C M))ys).
Proof.
  intros owner prog sigma closed admitted i rp fvs fs leaf ds v ty h before fieldBefore scope selected head arity width free
    f vs image result ys fit pre is inside.
  assert(bound:v<length prog)by(rewrite <-length_rev;apply nth_error_Some;rewrite selected;discriminate).
  assert(hole_bound:hiAt ctx v<hiAt ctx(length prog))by(unfold hiAt;lia).
  destruct(SourceCallLeafReading.generated_hole C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ds
    (hiAt ctx v)ty before fieldBefore scope hole_bound head free result ys fit pre)as[size element].
  change(length is=length(getAppArgs leaf))in size.
  change(P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (SpineModel.apps(sigma(hiAt ctx(length prog)-1-hiAt ctx v))is))in element.
  eapply SourceNodeIndexLanding.nested;try eassumption;lia.
Qed.
End Top.
End SourceGeneratedHoleLanding.
Print Assumptions SourceGeneratedHoleLanding.member.
Print Assumptions SourceGeneratedHoleLanding.nested.
