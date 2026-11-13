(** At a full carrier valuation, the checked call leaf is a type. Its
    actual stored hole application therefore cannot be the proof point;
    membership forces the whole index spine to fit, including Prop indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc CtorReturn FlatFieldTelescope
  StoredLfpDatum HoleSpineLanding TupleTower SourceFieldCallCore SourceCallLeafReading
  CallArgumentReadings RestoredTelescopeSyntax RestoredRecursivePath.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallIndexTyping.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono RestoredTelescopeSyntax.
Section Typing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation cv:=(em_cval model).
Theorem hole:forall prog i rp fvs fs sigma leaf ws ys v ty datum psi params X m,
  i<=length fs->v<hiAt ctx(length prog)->getAppFn leaf=EFVar v ty->
  sigma(hiAt ctx(length prog)-1-v)=StoredLfpDatum.holeValue C M H datum psi params X m->
  length(getAppArgs leaf)=length(StoredLfpDatum.indexFields datum m psi)->
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ws->
  HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)ws)ys->
  let is:=SourceCallLeafReading.walkValues C M H env model ctx phi prog i fs sigma ys(getAppArgs leaf)in
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi params
    (StoredLfpDatum.indexFields datum m psi)is /\
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)(StoredLfpDatum.indices C M H datum psi params m) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)).
Proof.
  intros prog i rp fvs fs sigma leaf ws ys v ty datum psi params X m before bound head holeValue arity result fit is.
  destruct(result ys fit)as[count[[denoted typed][element readings]]].
  assert(headValue:interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
    (readAt(hiAt ctx(length prog)+i+length ys)(getAppFn leaf))=StoredLfpDatum.holeValue C M H datum psi params X m).
  { rewrite head,FlatFieldTelescope.consList_append.
    replace(hiAt ctx(length prog)+i+length ys)with(hiAt ctx(length prog)+length(firstn i fs++ys))
      by(rewrite length_app,length_firstn,Nat.min_l by exact before;lia).
    rewrite(CallArgumentReadings.head_fvar C M H cv env phi _ _ _ _ _ bound);exact holeValue. }
  assert(typeValue:interp cv env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))
    (readAt(hiAt ctx(length prog)+i+length ys)leaf)=
    SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi params X m)is).
  { rewrite readAt_appFn,SpineModel.interp_apps,headValue,map_map;reflexivity. }
  assert(nonpoint:SpineModel.apps(StoredLfpDatum.holeValue C M H datum psi params X m)is<>P.pt C M).
  { rewrite <-typeValue;exact(@IsTy_ne_pt V ST _ typed). }
  assert(size:length is=length(StoredLfpDatum.indexFields datum m psi)).
  { unfold is,SourceCallLeafReading.walkValues;rewrite length_map;exact arity. }
  unfold ST in *;rewrite headValue in element.
  destruct(HoleSpineLanding.member C M H(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.indexFields datum m psi)params is
    (fun args=>P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)args))size nonpoint
    (SpineModel.apps(nth i fs(P.pt C M))ys)element)as[indexFit inside].
  split;[exact indexFit|split;[apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact indexFit|exact inside]].
Qed.
Theorem generated:forall prog i rp fvs fs sigma leaf ds v ty datum psi params X m,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  v<hiAt ctx(length prog)->getAppFn leaf=EFVar v ty->
  sigma(hiAt ctx(length prog)-1-v)=StoredLfpDatum.holeValue C M H datum psi params X m->
  length(getAppArgs leaf)=length(StoredLfpDatum.indexFields datum m psi)->
  (forall a,In a(getAppArgs leaf)->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->forall pre,
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))in
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi params
    (StoredLfpDatum.indexFields datum m psi)is /\
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)(StoredLfpDatum.indices C M H datum psi params m) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(X m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)).
Proof.
  intros prog i rp fvs fs sigma leaf ds v ty datum psi params X m before fieldBefore scope bound head holeValue arity free
    f vs image result ys fit pre is.
  pose proof(SourceCallLeafReading.indices C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ds
    before scope result ys fit pre(length pre)ltac:(lia))as equal.
  rewrite Nat.sub_diag in equal;cbn[skipn]in equal;specialize(equal free).
  change(is=SourceCallLeafReading.walkValues C M H env model ctx phi prog i fs sigma ys(getAppArgs leaf))in equal.
  rewrite equal;exact(hole prog i rp fvs fs sigma leaf(map fvarTypeD vs)ys v ty datum psi params X m
    fieldBefore bound head holeValue arity result fit).
Qed.
End Typing.
End SourceCallIndexTyping.
Print Assumptions SourceCallIndexTyping.generated.
