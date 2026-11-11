(** The deeper-container branch of actual generated-call landing.
    Executed node metadata determines the stored family, member, levels,
    parameter count and index count. Its computed call frame is admitted
    for fresh and cached nodes and contains the applied field value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel TupleTower
  BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono FlatTeleAcc
  SourceFieldCallCore SourceCallLeafReading SourceGeneratedContainerReading SourceCallNodeAdmission
  RestoredTelescopeSyntax RestoredRecursivePath StoredLfpDatum StoredFormerSignature StoredFormerLevels
  StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates StoredNestedArity
  SourcePosTree SourceNodeRuns SourceNodeOwners SourceNodeCoordinates SourceNodeList SourceNodeMetadata
  SourceCanonicalNodeGroup SourceNodeAdmissible NestedSubstitutionReading NestedPosDeriv LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceGeneratedContainerLanding.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono RestoredTelescopeSyntax NestedPositivity.
Section Landing.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cv:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cv.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cv presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cv.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cv datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cv datum.
Variables(ns:list PosTree)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Theorem checked:forall ops par b owner G prog sigma,
  let t:=SourceNodeOwners.entry ns b in
  let datum:=SourceNodeAdmissible.datum env own blocks ns b in
  let psi:=SourceNodeAdmissible.levels env ns phi b in
  0<b->SourceNodeRuns.Runs ops env ctx t->SourcePosTree.occurrence t=prog->
  SourceNodeAdmissible.Val C M H cv env ctx own blocks ns phi base xs root owner G prog sigma->
  (SourcePosTree.ancestor t=prog->prog<>[]->forall q,q<length prog->owner q=SourceNodeOwners.owner ns par b q)->
  forall i rp fvs fs leaf ds n us np ni ty,
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  getAppFn leaf=EConst n us->SourcePosTree.key t=mkNestKey n us(firstn np(getAppArgs leaf))->
  np<=length(getAppArgs leaf)->length(getAppArgs leaf)=np+ni->
  nestInstType ctx(hiAt ctx(length prog))(SourcePosTree.key t)=ret(ni,ty)->
  Forall(Scoped(hiAt ctx(length prog)))(firstn np(getAppArgs leaf))->
  (forall a,In a(skipn np(getAppArgs leaf))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))a=false)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cv env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn np(map(replaceFVars image)(getAppArgs leaf)))in
  let m:=SourceNodeAdmissible.component env own blocks ns b n in
  exists rho,SourceNodeAdmissible.Adm C M H cv env ctx own blocks ns phi base xs root par b G rho /\
    StoredLfpDatum.ParameterSat C M H datum psi rho /\
    HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi rho
      (StoredLfpDatum.indexFields datum m psi)is /\
    P.mem C(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)(StoredLfpDatum.indices C M H datum psi rho m) /\
    P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
      (P.app C M(StoredLfpDatum.carrier C M H datum psi rho m)(TupleTowers.tupW C M(StoredLfpDatum.indexLevel datum m psi)is)).
Proof.
  intros ops par b owner G prog sigma t datum psi positive run occurrence admitted owners
    i rp fvs fs leaf ds n us np ni ty before fieldBefore scope head key enough total instantiated scopes free f vs image result ys fit is m.
  assert(selected:datum=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
    by(apply SourceNodeCoordinates.datum;exact positive).
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cv own presentations cover ops t run)as[_[recorded group]].
  rewrite <-selected in recorded,group.
  assert(named:In n(StoredLfpDatum.names datum)).
  { apply(StoredContainerGroup.complete _ _ _ _ _ _ group).
    pose proof(proj1(proj2 run))as named;rewrite key in named;exact named. }
  destruct(StoredGroupCoordinates.member V datum n(StoredContainerCoverage.names_length C M H cv presentations datum recorded)named)
    as[bound name].
  change(m<StoredLfpDatum.members datum)in bound;change(StoredLfpDatum.member datum m=n)in name.
  pose proof(StoredContainerCoverage.clauses C M H cv presentations datum recorded)as clause.
  destruct(StoredFormerSyntax.telescope env cv datum(syntax datum recorded)m bound)as[decl[caps[found raw]]].
  assert(level_eq:psi=UniverseCompare.substFn phi(cv_lparams decl)us).
  { unfold psi,SourceNodeAdmissible.levels;rewrite(SourceNodeCoordinates.levels env ns phi b positive).
    fold t;rewrite key;cbn[keyName keyLevels];unfold SourceNodeList.levelParams;rewrite <-name,found;reflexivity. }
  destruct(SourceNodeMetadata.checked C M H env ctx cv own presentations cover syntax readings ops t run)
    as[lps[unique[arity[counts rest]]]].
  rewrite <-selected in counts.
  assert(param_count:np=length(StoredLfpDatum.params datum psi)).
  { rewrite counts,key;cbn[keyArgs];rewrite length_firstn,Nat.min_l by exact enough;reflexivity. }
  assert(index_count:length(getAppArgs leaf)-np=length(StoredLfpDatum.indexFields datum m psi)).
  { pose proof(StoredNestedArity.member C M H env ctx cv datum clause(syntax datum recorded)
      (StoredContainerCoverage.find_matches env ctx blocks cover)m bound decl caps us(firstn np(getAppArgs leaf))
      (hiAt ctx(length prog))ni ty found ltac:(rewrite name,<-key;exact instantiated)psi
      ltac:(rewrite length_firstn,Nat.min_l by exact enough;exact param_count))as count.
    rewrite total;replace(np+ni-np)with ni by lia;exact count. }
  exists(SourceNodeAdmissible.keyFrame C M H cv env ctx phi base prog sigma(keyArgs(SourcePosTree.key t)));split.
  - exact(SourceCallNodeAdmission.checked C M H cv env ctx own blocks ns phi base xs root ops par b owner G prog sigma
      positive run occurrence admitted owners).
  - pose proof(SourceGeneratedContainerReading.checked C M H env model ctx phi base xs datum clause
      (signatures datum recorded)(levels datum recorded)prog i rp fvs fs sigma leaf ds m decl caps us np
      before fieldBefore scope bound found ltac:(rewrite name;exact head)enough scopes free
      ltac:(rewrite <-level_eq;exact param_count)ltac:(rewrite <-level_eq;exact index_count)result ys fit)as landed.
    rewrite <-level_eq in landed.
    unfold SourceNodeAdmissible.keyFrame,NestedSubstitutionReading.readValues;rewrite key;cbn[keyArgs].
    exact landed.
Qed.
End Landing.
End SourceGeneratedContainerLanding.
Print Assumptions SourceGeneratedContainerLanding.checked.
