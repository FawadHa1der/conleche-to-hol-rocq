(** Actual root and ancestor call leaves at the full source valuation
    have fitted stored indices and inhabit their computed carrier fibre.
    Typehood, rather than prior index membership, excludes proof points. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping HoleMono SpineModel FlatTeleAcc SourceFrame SourceOpenBindings
  GeneratedPrefixClosed StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredFormerLevels
  StoredConstructorReading StoredContainerCoverage StoredGroupCoordinates NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeOwners SourceNodeHoleValue SourceNodeHoleIndexArity
  SourceRootValuation SourceRootMemberHole SourceFieldCallCore SourceCallLeafReading SourceCallIndexTyping
  RestoredTelescopeSyntax RestoredRecursivePath TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrueCallIndex.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping RestoredTelescopeSyntax.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variables(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Theorem member:
  StoredLfpDatum.Clause C M H own cval->StoredFormerSignature.Holds C M H own cval->
  StoredFormerSyntax.Holds env cval own->StoredFormerLevels.Holds env cval own->
  StoredLfpDatum.names own=ctxNames ctx->length(ctxNames ctx)=StoredLfpDatum.members own->
  (forall m cv caps,m<StoredLfpDatum.members own->Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx)->
  length(ctxParams ctx)=ctxNumParams ctx->SourceOpenBindings.Bound(ctxParams ctx)->
  ctxNumParams ctx<=length xs->length(StoredLfpDatum.params own phi)=ctxNumParams ctx->
  StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs)->
  forall prog i rp fvs fs leaf ds m ty,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->m<length(ctxNames ctx)->
  getAppFn leaf=EFVar(ctxNumParams ctx+m)ty->
  length(getAppArgs leaf)=length(StoredLfpDatum.indexFields own m phi)->
  (forall a,In a(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs(trueVal prog)leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->forall pre,
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))in
  let params:=SourceRootValuation.parameters ctx base xs in
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues own)(StoredLfpDatum.frozenEnv own)phi params
    (StoredLfpDatum.indexFields own m phi)is /\
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel own m phi)is)(StoredLfpDatum.indices C M H own phi params m) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(StoredLfpDatum.carrier C M H own phi params m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel own m phi)is)).
Proof.
  intros clause signature syntax levels names members common parameterCount bindings count storedCount satisfied
    prog i rp fvs fs leaf ds m ty before fieldBefore scope bound head arity free f vs image result ys fit pre is params.
  exact(SourceCallIndexTyping.generated C M H env model ctx phi base xs prog i rp fvs fs(trueVal prog)leaf ds
    (ctxNumParams ctx+m)ty own phi params(StoredLfpDatum.carrier C M H own phi params)m before fieldBefore scope
    ltac:(unfold hiAt;lia)head
    (SourceRootMemberHole.reading C M H env model ctx own clause signature syntax levels names members common parameterCount bindings
      phi base xs prog m count storedCount satisfied bound)arity free result ys fit pre).
Qed.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Theorem ancestor:forall(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)ops t prog v h,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let params:=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t in
  let m:=StoredGroupCoordinates.index datum(keyName(holeKey h))in
  SourceNodeRuns.Runs ops env ctx t->ctxNumParams ctx<=length xs->
  Forall GeneratedPrefixClosed.Closed(ctxParams ctx)->SourceNodeReadback.ClosedStack prog->
  nth_error(rev prog)v=Some h->length(SourcePosTree.ancestor t)<=v->
  (exists prefix,prog=prefix++SourcePosTree.ancestor t)->In h(SourceNodeOwners.group ctx t)->
  Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t))->
  StoredLfpDatum.ParameterSat C M H datum psi params->
  forall i rp fvs fs leaf ds ty,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  getAppFn leaf=EFVar(hiAt ctx v)ty->
  length(getAppArgs leaf)+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
  (forall a,In a(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs(trueVal prog)leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->forall pre,
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))in
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi params
    (StoredLfpDatum.indexFields datum m psi)is /\
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)(StoredLfpDatum.indices C M H datum psi params m) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(StoredLfpDatum.carrier C M H datum psi params m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)).
Proof.
  intros TupleExt ops t prog v h datum psi params m run count parameters stack selected before suffix belongs frames satisfied
    i rp fvs fs leaf ds ty fieldBefore valueBefore scope head arity free f vs image result ys fit pre is.
  destruct(SourceNodeHoleValue.reading C M H TupleExt env model ctx own presentations cover signatures syntax readings levels
    ops t phi base xs prog v h run count parameters stack selected before suffix belongs frames satisfied)as[bound value].
  pose proof(SourceNodeHoleIndexArity.group C M H env ctx cval own presentations cover syntax readings ops t run h belongs psi)as indexCount.
  assert(holeBound:hiAt ctx v<hiAt ctx(length prog)).
  { assert(v<length prog)by(rewrite <-length_rev;apply nth_error_Some;rewrite selected;discriminate);unfold hiAt;lia. }
  exact(SourceCallIndexTyping.generated C M H env model ctx phi base xs prog i rp fvs fs(trueVal prog)leaf ds
    (hiAt ctx v)ty datum psi params(StoredLfpDatum.carrier C M H datum psi params)m fieldBefore valueBefore scope
    holeBound head value ltac:(unfold m,datum;lia)free result ys fit pre).
Qed.
End Reading.
End SourceTrueCallIndex.
Print Assumptions SourceTrueCallIndex.ancestor.
