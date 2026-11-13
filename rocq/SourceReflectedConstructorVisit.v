(** An actual frame-head inference and reflected ancestor context give
    the old argument readings and stored parameter satisfaction. The
    visited constructor then yields its old crest reading, retained new
    field fit and new group context, with no raw argument-support premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot OpenTyping FlatTeleAcc HoleMono Tuple SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings SourceFramedReading NestedPosDeriv NestedSubstitutionReading
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  StoredContainerGroup StoredGroupValues StoredNestedContext SourceVisitedConstructorFit
  SourceModelExtension SourceTablePresence NestedStackSupport SourceSupportedStackExtension SourceVisitedFieldExtension SourceIndependentContextReflection
  SourceNestedFrameParameters StoredParameterBase.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReflectedConstructorVisit.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot OpenTyping NestedPositivity.
Section Visit.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)
  (phi:Name->nat)(mode:CheckMode)(fuel:nat)(ctx:NestCtx)(datum:StoredLfpDatum.Data V).
Local Abbreviation ops:=(opsAt mode fuel).
Local Abbreviation cval:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis signature:StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:StoredConstructorReading.Holds C M H datum env.
Hypothesis metadata:StoredContainerCoverage.BlockOk env ctx datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall d ty u,opEnsureSort ops env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits frame_out,
  StoredContainerGroup.Facts ctx datum(length vars)us ds grp->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))ds->Forall(SourceVariableBindings.Known vars)ds->
  SourceIndependentContextReflection.Reflect env next cval nextval phi vars->
  opInfer ops env(length vars)(mkAppN(EConst(fst(hd(NAnon,ESort LZero)grp))us)ds)=ret frame_out->
  StoredConstructorReading.Entry C M H datum env c j cv np nf->length us=length(cv_lparams cv)->length ds=np->
  PosD ops env ctx(ctors prog(length vars+length grp)us ds(map fst grp)(grpHoles(length vars)grp)cs)allTrees->In(cv,nf)cs->
  nestCrest(map fst grp)us ds(grpHoles(length vars)grp)(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  PosD ops env ctx(tele prog(length vars+length grp)nf 0 crest kinds fields res)visits->
  forall rho base X,
  Sat nextval next phi(SourceVariableBindings.ContextOf vars)rho->
  let psi:=UniverseCompare.substFn phi(cv_lparams cv)us in
  let params:=HoleMonotonicity.consList(NestedSubstitutionReading.readValues nextval next phi(length vars)rho ds)base in
  let target:=HoleMonotonicity.consList(StoredGroupValues.values C M H datum psi grp params X)rho in
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi params)X->
  forall t xs,StoredLfpDatum.Fits C M H datum psi params X t c j xs->
  SourceFramedReading.At env model phi target(length vars+length grp)crest /\
  HoleMonotonicity.SpineFit nextval next phi target(FlatTelescopeAccessibility.readFields(length vars+length grp)fields)xs /\
  Sat nextval next phi(SourceVariableBindings.ContextOf(vars++grpHoles(length vars)grp))target.
Proof.
  intros vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits frame_out
    group bound frames known reflected head_run stored levels count walk inside restored visit
    rho base X satisfied psi params target candidate t xs fits.
  pose proof(reflected rho satisfied)as old_sat.
  destruct(StoredConstructorReading.canonical C M H datum env c j cv np nf stored)as[canonical[canon[free sizes]]].
  assert(counts:forall valuation,length(StoredLfpDatum.params datum valuation)=length ds).
  { intro valuation;rewrite(proj1(sizes valuation));symmetry;exact count. }
  destruct(SourceNestedFrameParameters.checked C M H env model phi mode ctx datum clause signature syntax
    infer_calls defeq_calls eager_calls vars us ds grp(cv_lparams cv)fuel frame_out group
    (StoredConstructorReading.common_levels C M H datum env c j cv np nf stored)counts frames known head_run rho old_sat)
    as[old_parameters arguments].
  assert(old_args:forall a,In a ds->WellDenoted cval env phi rho(readAt(length vars)a)).
  { intros a member;exact(proj1(Forall_forall _ _)arguments a member). }
  assert(equal:NestedSubstitutionReading.readValues nextval next phi(length vars)rho ds=
    NestedSubstitutionReading.readValues cval env phi(length vars)rho ds).
  { unfold NestedSubstitutionReading.readValues;apply map_ext_in;intros a member.
    exact(proj1(SourceModelExtension.denotation env cval next nextval growth _ phi rho(old_args a member))). }
  assert(member:exists m,m<StoredLfpDatum.members datum).
  { destruct grp as[|p grp];[exfalso;exact(StoredContainerGroup.nonempty _ _ _ _ _ _ group eq_refl)|].
    destruct(StoredContainerGroup.members _ _ _ _ _ _ group p(or_introl eq_refl))as[m[bounded named]];exists m;exact bounded. }
  destruct member as[m member].
  assert(sat:StoredLfpDatum.ParameterSat C M H datum psi
    (HoleMonotonicity.consList(NestedSubstitutionReading.readValues cval env phi(length vars)rho ds)base)).
  { apply(StoredParameterBase.rebase C M H env cval datum clause signature syntax m psi _ rho base member).
    - unfold NestedSubstitutionReading.readValues;rewrite length_map;exact(eq_sym(counts psi)).
    - exact old_parameters. }
  unfold target,params in *;rewrite equal in *.
  destruct(SourceVisitedConstructorFit.checked C M H env model phi ops ctx datum clause signature syntax readings metadata lookup
    (infer_calls fuel)sort normal vars us ds grp cs prog allTrees c j cv np nf crest kinds fields res visits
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
End SourceReflectedConstructorVisit.
Print Assumptions SourceReflectedConstructorVisit.checked.
