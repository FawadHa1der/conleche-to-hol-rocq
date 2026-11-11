(** An executed plain case-three fire check supplies the retained payload
    and its exact result indices. All constructor fits and parameter/value
    comparisons below are derived from the actual checking calls. The
    recursor prefix still supplies its already-typed parameter telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatBlockAccess FlatBlockValues
  CtorDataExtraction CtorCheckFacts FormerReplacementReading SourceClaims SourceFramedReading SourceFrame
  SourceIotaCertificates SourceComparisonValues SourceModelExtension SourceConstructorResidual
  SpineModel IotaExecution PlainCaseThreeFit PlainFireParameters PlainFireUniverse
  SourceCertifiedPayload SourceRuntimeRetainedIndices.
Import ListNotations.
Unset Implicit Arguments.
Module PlainCaseThreePayload.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma strip_arity:forall n T fs body,InductiveBlocks.stripPis n T=Some(fs,body)->SpineModel.teleArity n T=true.
Proof.
  induction n;intros T fs body hs;[reflexivity|].
  destruct T;try discriminate;cbn[InductiveBlocks.stripPis]in hs.
  destruct(InductiveBlocks.stripPis n T2)as[[ds tail]|]eqn:ht;try discriminate.
  cbn[SpineModel.teleArity];exact(IHn T2 ds tail ht).
Qed.
Section Payload.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(declOps:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V).
Local Abbreviation cval:=(em_cval model).
Variables(next:Env)(nextModel:EnvModel next)(theta:Name->nat)(ops:CheckerOps)
  (dep:nat)(gamma:list Expr)(rho:nat->V)(recval:ConstantVal)(us:list Level)(args:list Expr).
Local Abbreviation nextval:=(em_cval nextModel).
Local Abbreviation phi:=(Level_substFn theta(cv_lparams recval)us).
Local Abbreviation vals:=(fun es=>map(fun e=>interp nextval next theta rho(readAt dep e))es).
Local Abbreviation parameters:=(firstn(ctxNumParams ctx)(vals args)).
Local Abbreviation params:=(HoleMonotonicity.consList parameters base).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params carrier).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w(length(ctxNames ctx))u ids params).
Local Abbreviation Ready:=(SourceComparisonValues.Ready next nextModel theta dep gamma rho).
Local Abbreviation Good:=(SourceIotaCertificates.Good next nextModel theta dep gamma rho).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Hypothesis source_equal:forall d a b,opDefEq declOps env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis source_types:forall psi cv,checkConstantVal declOps env cv=ret tt->forall r,
  WellDenoted cval env psi r(cv_type cv) /\IsTy(interp cval env psi r(cv_type cv)).
Hypothesis source_normal:forall d e nf,opWhnf declOps env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis infer_calls:forall e T,opInfer ops next dep e=ret T->SourceClaims.Full next nextModel theta dep e T.
Hypothesis equal_calls:forall a b,opDefEq ops next dep a b=ret true->SourceClaims.DefEq next nextModel theta dep a b.
Theorem checked:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->
  forall source name m ni prop large ctor nf former out sorts recorded datum,
  checkSumCtor declOps source env name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large ctor nf former=ret(out,sorts)->
  cv_lparams ctor=ctxLps ctx->m<length(ctxNames ctx)->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m->
  ConstructorDataExtraction.DatumMatches declOps env ctx holes(ctor,nf)recorded datum->
  SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest datum)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  hasFvar(cv_type former)=false->bvarBound(cv_type former)=0->
  (forall r,WellDenoted cval env phi r(cv_type former) /\IsTy(interp cval env phi r(cv_type former)))->
  forall pds pbody cds cbody fs leaf,
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type former)=Some(pds,pbody)->
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type ctor)=Some(cds,cbody)->
  InductiveBlocks.stripPis nf cbody=Some(fs,leaf)->
  HoleMonotonicity.SpineFit cval env phi base pds parameters->
  forall mode mi rp rule ctorName ctorUs margs,
  verifiedChecks mode=true->rr_fire rule=FirePlain->rr_ctorParams rule=ctxNumParams ctx->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops next dep recval mi rp rule ctor us ctorUs args margs=ret true->
  Env_find next ctorName=Some(CICtor ctor(ctxNumParams ctx)nf)->
  length ctorUs=length(cv_lparams ctor)->length us=length(cv_lparams recval)->
  (forall n,In n(cv_lparams ctor)->In n(cv_lparams recval))->
  length gamma=dep->Sat nextval next theta gamma rho->Forall Ready args->Forall Ready margs->
  length margs=ctxNumParams ctx+nf->
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some residual /\
    vals margs=parameters++skipn(ctxNumParams ctx)(vals margs) /\
    HoleMonotonicity.SpineFit cval env phi frame(FlatBlockAccessibility.normalFields ctx datum)
      (skipn(ctxNumParams ctx)(vals margs)) /\
    map(interp cval env phi(HoleMonotonicity.consList(skipn(ctxNumParams ctx)(vals margs))frame))
      (FlatBlockAccessibility.resultIndices ctx datum)=vals(skipn(ctxNumParams ctx)(getAppArgs residual)) /\
    SpineModel.TeleFit cval env phi rho(cv_type ctor)(vals margs)rest /\
    Good residual /\WellDenoted nextval next theta rho(readAt dep residual) /\
    IsTy(interp nextval next theta rho(readAt dep residual)) /\
    WellDenoted nextval next theta rho(readAt dep(mkAppN(EConst ctorName ctorUs)margs)) /\
    interp nextval next theta rho(readAt dep(mkAppN(EConst ctorName ctorUs)margs)) ∈ˢ
      interp nextval next theta rho(readAt dep residual).
Proof.
  intros p cvs holes hc source name m ni prop large ctor nf former out sorts recorded datum
    hctor hl hm hmember hdatum hann happ hfree hbound htyped pds pbody cds cbody fs leaf hp hcp hfs hparams
    mode mi rp rule ctorName ctorUs margs hmode hplain hnp hcase hrun hlookup hcu hru hnames hdepth hsat ha hma hlen.
  assert(hgood:Forall Good margs).
  { eapply Forall_impl;[|exact hma];intros a h;exact(proj1 h). }
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor)
    as[he[hchecked[allfields[body[pfvs[ptail[tfvs[ttail[fvs[rest0[hs more]]]]]]]]]]].
  assert(harity:SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))=true).
  { rewrite hlen;exact(strip_arity _ _ _ _ (SourceConstructorResidual.strip_levels _ _ _ _ _ _ hs)). }
  destruct(PlainCaseThreeFit.stored env model next nextModel declOps extension source_types theta ops dep gamma rho infer_calls equal_calls
    source name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large ctor nf former out sorts hctor
    mode recval mi rp rule ctorName us ctorUs args margs hmode hplain hcase hrun hlookup hcu hru hnames
    hdepth hsat hgood harity)as[residual[rest[hres[hfit hremaining]]]].
  pose proof(PlainFireParameters.compared next nextModel theta ops dep gamma rho equal_calls mode recval mi rp rule ctor us ctorUs
    args margs(ctxNumParams ctx)hmode hplain hnp hcase hrun hsat ha hma)as hcomp.
  assert(hps:length(firstn(ctxNumParams ctx)(vals margs))=ctxNumParams ctx).
  { rewrite length_firstn,length_map,hlen;apply Nat.min_l;lia. }
  assert(hxs:length(skipn(ctxNumParams ctx)(vals margs))=nf).
  { rewrite length_skipn,length_map,hlen;lia. }
  destruct(SourceCertifiedPayload.fields C M H env model phi declOps ctx w u ids data base parameters source_equal
    (source_types phi)source_normal p cvs holes hc source name ni prop large ctor nf former out sorts recorded datum
    hctor hl hdatum hann happ hfree hbound htyped pds pbody cds cbody fs leaf hp hcp hfs hparams
    (firstn(ctxNumParams ctx)(vals margs))(skipn(ctxNumParams ctx)(vals margs))rho rest hps hxs
    ltac:(rewrite firstn_skipn;exact hfit)hcomp)as[heq[hfields hresult]].
  assert(hparameters:length parameters=ctxNumParams ctx)by(now rewrite <-heq).
  assert(hvalues:vals margs=parameters++skipn(ctxNumParams ctx)(vals margs)).
  { rewrite <-heq;symmetry;apply firstn_skipn. }
  assert(hsc:forall a,In a margs->FlatPositivityMono.Scoped dep a).
  { intros a hin;pose proof(proj1(Forall_forall _ _)hma a hin)as hra.
    exact(SourceFramedReading.scope _ _ (proj1(proj1 hra))). }
  pose proof(SourceRuntimeRetainedIndices.reading C M H env model phi declOps ctx w u ids data base parameters(source_types phi)
    next nextModel extension p cvs holes hc hparameters source name m ni prop large ctor nf former out sorts recorded datum
    hctor hl hm hmember hdatum(proj1 hann)happ theta ctorUs margs residual dep rho(skipn(ctxNumParams ctx)(vals margs))rest
    hcu hlen hxs(PlainFireUniverse.plain mode ops next dep recval mi rp rule ctor us ctorUs args margs
      hmode hplain hcase hrun hru hnames theta)hsc hres hvalues
      (eq_ind _ (fun vs=>SpineModel.TeleFit cval env phi rho(cv_type ctor)vs rest)hfit _ hvalues))as hindices.
  exists residual,rest;split;[exact hres|split;[exact hvalues|split;[exact hfields|split;[exact hindices|split;[exact hfit|exact hremaining]]]]].
Qed.
End Payload.
End PlainCaseThreePayload.
Print Assumptions PlainCaseThreePayload.checked.
