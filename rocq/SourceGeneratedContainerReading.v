(** A generated recursive call whose leaf is a stored container reads
    that container's actual carrier. The K53-restored index expressions
    and the source key parameters are evaluated at their exact frames. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel TupleTower
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc FlatFieldTelescope
  SourceSpines SourceFieldCallCore SourceCallLeafReading CallSubstitutionReading
  RestoredTelescopeSyntax RestoredRecursivePath StoredLfpDatum StoredFormerSignature StoredFormerLevels
  SourcePreservingContainerLeaf LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedContainerReading.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono RestoredTelescopeSyntax.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation cv:=(em_cval model).
Variable datum:StoredLfpDatum.Data V.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cv.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cv.
Hypothesis levels:StoredFormerLevels.Holds env cv datum.
Theorem checked:forall prog i rp fvs fs sigma leaf ds m decl caps us np,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  m<StoredLfpDatum.members datum->Env_find env(StoredLfpDatum.member datum m)=Some(CIInd decl caps)->
  getAppFn leaf=EConst(StoredLfpDatum.member datum m)us->np<=length(getAppArgs leaf)->
  Forall(Scoped(hiAt ctx(length prog)))(firstn np(getAppArgs leaf))->
  (forall a,In a(skipn np(getAppArgs leaf))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let psi:=UniverseCompare.substFn phi(cv_lparams decl)us in
  np=length(StoredLfpDatum.params datum psi)->
  length(getAppArgs leaf)-np=length(StoredLfpDatum.indexFields datum m psi)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn np(map(replaceFVars image)(getAppArgs leaf)))in
  let ps:=map(fun a=>interp cv env phi sigma(readAt(hiAt ctx(length prog))a))(firstn np(getAppArgs leaf))in
  let rho:=HoleMonotonicity.consList ps base in
  StoredLfpDatum.ParameterSat C M H datum psi rho /\
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
    (StoredLfpDatum.indexFields datum m psi)is /\
  P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)(StoredLfpDatum.indices C M H datum psi rho m) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(StoredLfpDatum.carrier C M H datum psi rho m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)).
Proof.
  intros prog i rp fvs fs sigma leaf ds m decl caps us np before fieldBefore scope member found head enough scopes free
    psi params index_count f vs image result ys fit is ps rho.
  destruct(result ys fit)as[size[[denoted typed][element rest]]].
  set(d:=hiAt ctx(length prog)+i+length ys)in *.
  set(walk:=HoleMonotonicity.consList ys(HoleMonotonicity.consList(firstn i fs)sigma))in *.
  assert(shape:readAt d leaf=mkAppN(EConst(StoredLfpDatum.member datum m)us)
    (map(readAt d)(firstn np(getAppArgs leaf))++map(readAt d)(skipn np(getAppArgs leaf)))).
  { rewrite <-map_app,firstn_skipn;rewrite <-(mkAppN_getApp leaf)at 1;rewrite SourceSpines.reading,head;reflexivity. }
  assert(parameter_values:map(interp cv env phi walk)(map(readAt d)(firstn np(getAppArgs leaf)))=ps).
  { unfold ps;rewrite map_map;apply map_ext_in;intros a inside;unfold walk,d.
    rewrite FlatFieldTelescope.consList_append.
    replace(hiAt ctx(length prog)+i+length ys)with(hiAt ctx(length prog)+length(firstn i fs++ys))
      by(rewrite length_app,length_firstn,Nat.min_l by exact fieldBefore;lia).
    apply CallSubstitutionReading.old_read;exact(proj1(Forall_forall _ _)scopes a inside). }
  assert(index_values:map(interp cv env phi walk)(map(readAt d)(skipn np(getAppArgs leaf)))=is).
  { pose proof(SourceCallLeafReading.indices C M H env model ctx phi base xs prog i rp fvs fs sigma leaf ds
      before scope result ys fit[]np ltac:(cbn;lia))as same.
    cbn[length List.app]in same;rewrite Nat.sub_0_r in same;specialize(same free).
    unfold SourceCallLeafReading.walkValues in same;rewrite map_map;exact(eq_sym same). }
  assert(application:interp cv env phi walk(readAt d leaf)=
    SpineModel.apps(interp cv env phi walk(readAt d(getAppFn leaf)))
      (map(fun a=>interp cv env phi walk(readAt d a))(getAppArgs leaf))).
  { rewrite <-(mkAppN_getApp leaf)at 1;rewrite SourceSpines.reading,SpineModel.interp_apps,map_map;reflexivity. }
  change(P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (SpineModel.apps(interp cv env phi walk(readAt d(getAppFn leaf)))
      (map(fun a=>interp cv env phi walk(readAt d a))(getAppArgs leaf))))in element.
  rewrite <-application in element;rewrite shape in denoted,typed,element.
  destruct(SourcePreservingContainerLeaf.reading C M H env cv datum clause signature m decl caps member found
    (@em_cval_congr V ST env model)(StoredFormerLevels.named env cv datum levels m decl caps member found)
    phi us(map(readAt d)(firstn np(getAppArgs leaf)))(map(readAt d)(skipn np(getAppArgs leaf)))
    ltac:(rewrite length_map,length_firstn,Nat.min_l by exact enough;exact params)
    ltac:(rewrite length_map,length_skipn;exact index_count)walk base denoted typed)
    as[arity[sat[index_fit[index_mem reading]]]].
  unfold SourcePreservingContainerLeaf.SourcePreservingContainerLeaf.values in sat,index_fit,index_mem,reading.
  unfold ST in *.
  rewrite parameter_values in sat,index_fit,index_mem,reading;rewrite index_values in index_fit,index_mem,reading.
  unfold SourcePreservingContainerLeaf.SourcePreservingContainerLeaf.term in reading.
  rewrite reading in element.
  change(P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)(P.app C M(StoredLfpDatum.carrier C M H datum psi rho m)
    (TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)))in element.
  exact(conj sat(conj index_fit(conj index_mem element))).
Qed.
End Reading.
End SourceGeneratedContainerReading.
Print Assumptions SourceGeneratedContainerReading.checked.
