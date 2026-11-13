(** A fitted stored constructor has a typed source crest and fits the
    retained fields of its actual visit. All source inference, sort and
    level-uniqueness checks are extracted from the full constructor walk. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity OpenTyping FlatTeleAcc HoleMono Tuple FormerCheckFacts SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings SourceFramedReading NestedPosDeriv NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues SourceStoredNestedConstructor SourceStoredNestedCrest NestedVisitedCrest.
Import ListNotations.
Unset Implicit Arguments.
Module SourceVisitedConstructorFit.
Import BlockInstallation BlockPositivity OpenTyping NestedPositivity.
Section Fit.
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
Theorem checked:forall vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->length us=length(cv_lparams cv)->length ds=np->
  PosD ops env ctx(ctors prog(length vars+length grp)us ds(map fst grp)(grpHoles(length vars)grp)cs)allTrees->In(cv,nf)cs->
  nestCrest(map fst grp)us ds(grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  PosD ops env ctx(tele prog(length vars+length grp)nf 0 crest kinds fields res)visits->
  forall rho base X,
  Sat cval env phi(SourceVariableBindings.ContextOf vars)rho->
  (forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a))->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  StoredLfpDatum.ParameterSat C M H datum psi params->
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params)X->
  forall t xs,StoredLfpDatum.Fits C M H datum psi params X t c j xs->
  SourceFramedReading.At env model phi target(length vars+length grp)crest /\
  HoleMonotonicity.SpineFit cval env phi target(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs.
Proof.
  intros vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits
    group bound frames known stored levels count walk inside restored visit rho base X old args psi params target sat candidate t xs fits.
  destruct(NestedVisitedCrest.checked ops env ctx _ _ _ _ _ _ _ _ walk cv nf inside crest restored)
    as[unique[ty[u[inferred sorted]]]].
  split.
  - exact(SourceStoredNestedCrest.typed C M H env model phi ops ctx datum clause signature syntax readings lookup infer sort
      vars us ds grp c j cv np nf crest ty u group stored count bound frames known restored inferred sorted rho base X old args sat candidate).
  - apply(proj2(SourceStoredNestedConstructor.constructor C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
      infer sort normal vars us ds grp c j cv np nf crest ty u prog kinds fields res visits group bound frames known stored
      (FormerCheckFacts.name_nodup_true _ unique)levels count restored inferred sorted visit rho base X old args sat candidate xs)).
    exact(proj1(proj2 fits)).
Qed.
End Fit.
End SourceVisitedConstructorFit.
Print Assumptions SourceVisitedConstructorFit.checked.
