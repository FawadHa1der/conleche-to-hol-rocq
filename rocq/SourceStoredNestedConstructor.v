(** The accepted nested constructor walk reads exactly the recorded
    fields at each candidate tuple. Both the actual source context and
    its inferred crest typing are constructed here, rather than assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping FlatTeleAcc HoleMono Tuple SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings NestedPosDeriv NestedSubstitutionReading StoredLfpDatum
  StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage StoredContainerGroup
  StoredGroupValues SourceStoredNestedFields SourceStoredNestedCrest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredNestedConstructor.
Import BlockInstallation BlockPositivity OpenTyping.
Section Fields.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem constructor:forall vars us ds grp c j cv np nf crest ty u prog kinds fields res trees,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->SourceOpenBindings.Bound vars->
  Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->
  NoDup(cv_lparams cv)->length us=length(cv_lparams cv)->length ds=np->
  nestCrest(map fst grp)us ds(NestedPositivity.grpHoles(length vars)grp)
    (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  opInfer ops env(length vars+length grp)crest=ret ty->opEnsureSort ops env(length vars+length grp)ty=ret u->
  NestedPositivity.PosD ops env ctx(NestedPositivity.tele prog(length vars+length grp)nf 0 crest kinds fields res)trees->
  forall rho base X,
  Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let ps:=NestedSubstitutionReading.readValues cval env phi(length vars)rho ds in
  let params:=HoleMonotonicity.consList ps base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
    (StoredLfpDatum.indices C M H datum psi params)X->
  forall xs,
  HoleMonotonicity.SpineFit cval env phi target(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs<->
  HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues datum)(StoredLfpDatum.frozenEnv datum)psi
    (StoredLfpDatum.frame C M H datum psi params X)(StoredLfpDatum.fields datum psi c j)xs.
Proof.
  intros vars us ds grp c j cv np nf crest ty u prog kinds fields res trees group bound frames known stored unique levels count run
    inferred sorted deriv rho base X old arguments psi ps params target satisfied candidate xs.
  apply(SourceStoredNestedFields.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata normal
    (length vars)us ds grp c j cv np nf crest prog kinds fields res trees group frames stored unique levels count run deriv rho base X
    satisfied candidate).
  exact(SourceStoredNestedCrest.typed C M H env model phi ops ctx datum clause signature syntax readings lookup infer sort
    vars us ds grp c j cv np nf crest ty u group stored count bound frames known run inferred sorted rho base X old arguments satisfied candidate).
Qed.
End Fields.
End SourceStoredNestedConstructor.
Print Assumptions SourceStoredNestedConstructor.constructor.
