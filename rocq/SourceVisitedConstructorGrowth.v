(** A candidate fitted to a stored constructor gives both the old
    executed crest reading and the installed model's retained field fit.
    Only local supported contexts are reflected; source services stay in
    their executed environment. The enlarged group context is constructed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping FlatTeleAcc HoleMono Tuple SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings SourceFramedReading NestedPosDeriv NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues StoredNestedContext SourceVisitedConstructorFit
  SourceModelExtension SourceTablePresence NestedStackSupport SourceSupportedStackExtension SourceVisitedFieldExtension.
Import ListNotations.
Unset Implicit Arguments.
Module SourceVisitedConstructorGrowth.
Import BlockInstallation BlockPositivity OpenTyping NestedPositivity.
Section Visit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis tables:env_tables next=env_tables env.
Hypothesis presence:SourceTablePresence.Holds env.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer:forall d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  NestedStackSupport.Args env(map fvarTypeD vars)->NestedStackSupport.Args env ds->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->length us=length(cv_lparams cv)->length ds=np->
  PosD ops env ctx(ctors prog(length vars+length grp)us ds(map fst grp)(grpHoles(length vars)grp)cs)allTrees->In(cv,nf)cs->
  nestCrest(map fst grp)us ds(grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  PosD ops env ctx(tele prog(length vars+length grp)nf 0 crest kinds fields res)visits->
  forall rho base X,
  Sat nextval next phi(SourceVariableBindings.ContextOf vars)rho->
  (forall a,In a ds->WellDenoted nextval next phi rho(readAt(length vars)a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues nextval next phi(length vars)rho ds)base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params)X->
  forall t xs,StoredLfpDatum.Fits C M H datum psi params X t c j xs->
  SourceFramedReading.At env model phi target(length vars+length grp)crest /\
  HoleMonotonicity.SpineFit nextval next phi target(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs /\
  Sat nextval next phi(SourceVariableBindings.ContextOf(vars++grpHoles(length vars)grp))target.
Proof.
  intros vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits
    group bound frames known supported args_supported stored levels count walk inside restored visit
    rho base X satisfied arguments psi params target sat candidate t xs fits.
  assert(old_sat:Sat cval env phi(SourceVariableBindings.ContextOf vars)rho).
  { apply(proj1(SourceSupportedStackExtension.context env next cval nextval growth tables presence
      (SourceVariableBindings.ContextOf vars)(NestedStackSupport.context env vars supported)phi rho));exact satisfied. }
  assert(old_args:forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a)).
  { intros a member;exact(SourceSupportedStackExtension.argument env next cval nextval growth tables presence
      (length vars)a(proj1(Forall_forall _ _)args_supported a member)phi rho(arguments a member)). }
  pose proof(SourceSupportedStackExtension.values env next cval nextval growth(length vars)ds args_supported phi rho)as equal.
  unfold target,params in *;rewrite equal in *.
  destruct(SourceVisitedConstructorFit.checked C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    infer sort normal vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits
    group bound frames known stored levels count walk inside restored visit rho base X old_sat old_args sat candidate t xs fits)
    as[crest_type field_fit].
  split;[exact crest_type|split].
  - apply(proj1(SourceVisitedFieldExtension.fit C M H env model next nextval phi ops ctx growth normal
      _ _ _ _ _ _ _ _ visit _ crest_type xs));exact field_fit.
  - apply(SourceSupportedStackExtension.satisfaction env next cval nextval growth).
    exact(StoredNestedContext.satisfied C M H env cval ctx datum clause signature syntax readings lookup
      vars us ds grp c j cv np nf group stored count frames phi rho base X old_sat old_args sat candidate).
Qed.
End Visit.
End SourceVisitedConstructorGrowth.
Print Assumptions SourceVisitedConstructorGrowth.checked.
