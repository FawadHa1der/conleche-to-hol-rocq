(** Actual full constructor and index certificates recover the graph rule's
    fitted retained payload, exact expected index and injection membership.
    Prepared arguments require only structural Good; their denotation follows
    from the executed certificates. No nonpoint-major assumption is used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatBlockAccess FlatBlockValues
  CtorDataExtraction CtorCheckFacts FormerReplacementReading SourceClaims SourceFramedReading SourceFrame
  SourceIotaCertificates SourceComparisonValues SourceModelExtension SourceConstructorResidual
  SpineModel IotaExecution PlainCaseThreeFit PlainFireParameters PlainFireUniverse
  SourceCertifiedPayload SourceRuntimeRetainedIndices PlainCaseThreePayload SourceCaseThreeArguments
  SourceRetainedConstructor SourceResidualIndexFit SourceCheckedIndexVector SourceDeclaration
  ConstructorParameterFit CurriedFormerInstall CurriedConstructorInstall ConstructorDecoding IndexedCtor TupleTower SourceProjectionTypes CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module PlainCaseThreeGraphFit.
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
  forall source name m ni prop large ctor nf former out sorts recorded datum j,
  checkSumCtor declOps source env name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large ctor nf former=ret(out,sorts)->
  cv_lparams ctor=ctxLps ctx->m<length(ctxNames ctx)->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m->
  nth_error(data m)j=Some datum->
  ConstructorDataExtraction.DatumMatches declOps env ctx holes(ctor,nf)recorded datum->
  SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest datum)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  hasFvar(cv_type former)=false->bvarBound(cv_type former)=0->
  (forall r,WellDenoted cval env phi r(cv_type former) /\IsTy(interp cval env phi r(cv_type former)))->
  forall pds pbody cds cbody fs leaf ileaf,
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type former)=Some(pds,pbody)->
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type ctor)=Some(cds,cbody)->
  InductiveBlocks.stripPis nf cbody=Some(fs,leaf)->
  InductiveBlocks.stripPis ni pbody=Some(ids m,ileaf)->
  HoleMonotonicity.SpineFit cval env phi base pds parameters->
  forall mode mi rp rule ctorName ctorUs margs,
  verifiedChecks mode=true->rr_fire rule=FirePlain->rr_ctorParams rule=ctxNumParams ctx->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops next dep recval mi rp rule ctor us ctorUs args margs=ret true->
  Env_find next ctorName=Some(CICtor ctor(ctxNumParams ctx)nf)->
  length ctorUs=length(cv_lparams ctor)->length us=length(cv_lparams recval)->
  (forall n,In n(cv_lparams ctor)->In n(cv_lparams recval))->
  length gamma=dep->Sat nextval next theta gamma rho->Forall Ready args->Forall Good margs->
  length margs=ctxNumParams ctx+nf->mi-rp=ni->mi<=length args->
  SourceProjectionTypes.head nextval next theta name ctorUs=
    CurriedFormerInstallation.curried C M H cval env phi ctx w u ids data base pds m->
  SourceProjectionTypes.head nextval next theta ctorName ctorUs=
    CurriedConstructorInstallation.curried C M H cval env phi ctx w u ids data base cds m j->
  HoleMonotonicity.SpineFit cval env phi params(ids m)(vals(skipn rp(firstn mi args)))->
  let xs:=skipn(ctxNumParams ctx)(vals margs)in
  let is:=vals(skipn rp(firstn mi args))in
  ConstructorDecoding.Fit C M H cval env phi u
    (MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params)
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)carrier m(TupleTowers.tupW C M(u m)is)j xs /\
  IndexedConstructors.injection C M w j xs ∈ˢ P.app C M(carrier m)(TupleTowers.tupW C M(u m)is) /\
  WellDenoted nextval next theta rho(readAt dep(mkAppN(EConst ctorName ctorUs)margs)) /\
  interp nextval next theta rho(readAt dep(mkAppN(EConst ctorName ctorUs)margs))=IndexedConstructors.injection C M w j xs.
Proof.
  intros p cvs holes hc source name m ni prop large ctor nf former out sorts recorded datum j
    hctor hl hm hmember hd hdatum hann happ hfree hbound htyped pds pbody cds cbody fs leaf ileaf
    hp hcp hfs histrip hparams mode mi rp rule ctorName ctorUs margs hmode hplain hnp hcase hrun hlookup
    hcu hru hnames hdepth hsat ha hma hlen hni hmi hformer hconstructor expected xs is.
  pose proof(proj1(ConstructorParameterFit.checked_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor))as hchecked.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor)
    as[he[_[allfields[body[pfvs[ptail[tfvs[ttail[fvs[rest0[hs more]]]]]]]]]]].
  assert(harity:SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))=true).
  { rewrite hlen;exact(PlainCaseThreePayload.strip_arity _ _ _ _ (SourceConstructorResidual.strip_levels _ _ _ _ _ _ hs)). }
  pose proof(SourceCaseThreeArguments.ready next nextModel theta ops dep gamma rho infer_calls equal_calls
    mode recval mi rp rule ctorName ctor(ctxNumParams ctx)nf us ctorUs args margs hmode hcase hrun hlookup hcu
    (SourceDeclaration.checked_scope _ _ _ hchecked)hdepth hsat hma harity)as ready.
  destruct(PlainCaseThreePayload.checked C M H env model declOps ctx w u ids data base next nextModel theta ops dep gamma rho
    recval us args extension source_equal source_types source_normal infer_calls equal_calls p cvs holes hc source name m ni prop large
    ctor nf former out sorts recorded datum hctor hl hm hmember hdatum hann happ hfree hbound htyped pds pbody cds cbody fs leaf
    hp hcp hfs hparams mode mi rp rule ctorName ctorUs margs hmode hplain hnp hcase hrun hlookup hcu hru hnames
    hdepth hsat ha ready hlen)as(residual&rest&hres&hvalues&hfields&hindices&hfit&hgood&hwr&hTr&hwm&hmem).
  assert(hpLen:length pds=ctxNumParams ctx)by(exact(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hp))).
  assert(hiLen:length(ids m)=ni)by(exact(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ histrip))).
  assert(hargs:Forall(fun a=>bvarBound a=0)margs).
  { apply Forall_forall;intros a hin;pose proof(proj1(Forall_forall _ _)hma a hin)as[hf _];exact(proj1(proj2 hf)). }
  assert(hlevels:length ctorUs=length(ctxLps ctx))by(now rewrite <-hl).
  destruct(SourceResidualIndexFit.certified C M H cval env phi ctx w u ids data base pds m next nextval theta dep rho
    declOps source name(ctxLps ctx)ni(ctxSort ctx)prop large ctor nf former out sorts hctor hl hpLen hiLen
    ctorUs margs residual hlevels hlen hargs hres hformer hTr _ hmem)as[pfitted[ifitted cmem]].
  assert(hps:length parameters=ctxNumParams ctx).
  { rewrite(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hparams);exact hpLen. }
  assert(hfirst:firstn(ctxNumParams ctx)(vals margs)=parameters).
  { etransitivity;[exact(f_equal(firstn(ctxNumParams ctx))hvalues)|].
    change(firstn(ctxNumParams ctx)(parameters++xs)=parameters).
    rewrite firstn_app,firstn_all2 by lia.
    replace(ctxNumParams ctx-length parameters)with 0 by lia;apply app_nil_r. }
  pose proof(eq_ind _ (fun ps=>HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)
    (ids m)(vals(skipn(ctxNumParams ctx)(getAppArgs residual))))ifitted _ hfirst)as ifitted'.
  pose proof(eq_ind _ (fun ps=>interp nextval next theta rho(readAt dep(mkAppN(EConst ctorName ctorUs)margs)) ∈ˢ
    P.app C M(CurriedFormerInstallation.carrierAt C M H cval env phi ctx w u ids data(HoleMonotonicity.consList ps base)m)
      (TupleTowers.tupW C M(u m)(vals(skipn(ctxNumParams ctx)(getAppArgs residual)))))cmem _ hfirst)as cmem'.
  destruct(SourceConstructorResidual.result declOps source env name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)
    prop large ctor nf former out sorts hctor hl ctorUs margs residual hlevels hlen hargs hres)as[hh[hn[hpv hilen]]].
  pose proof(SourceCheckedIndexVector.checked env model phi base next nextModel theta ops dep gamma rho equal_calls
    mode recval mi rp rule ctor us ctorUs args margs residual(ctxNumParams ctx)ni hmode hnp hni hmi hcase hrun hres hilen
    hsat(conj hgood hwr)ha(cv_type former)pds pbody(ids m)ileaf parameters hp histrip(proj1(htyped base))hparams ifitted' expected)as index_eq.
  assert(constructorParams:HoleMonotonicity.SpineFit cval env phi base cds parameters).
  { apply(proj2(ConstructorParameterFit.constructor_fit env model phi declOps source_equal(source_types phi)
      source name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large ctor nf former out sorts pds pbody cds cbody
      hctor hfree hbound htyped hp hcp base parameters));exact hparams. }
  pose proof(SourceRetainedConstructor.value C M H cval env phi ctx w u ids data base parameters
    m j datum hd cds constructorParams xs hfields next nextval theta dep rho ctorName ctorUs margs hconstructor hvalues)as hvalue.
  split.
  - apply(SourceRetainedConstructor.fitted C M H cval env phi ctx w u ids data base parameters m j datum hd xs is hfields).
    exact(eq_trans hindices index_eq).
  - split;[|split;[exact hwm|exact hvalue]].
    exact(eq_rect _ (fun y=>y ∈ˢ P.app C M(carrier m)(TupleTowers.tupW C M(u m)is))
      (eq_rect _ (fun iv=>interp nextval next theta rho(readAt dep(mkAppN(EConst ctorName ctorUs)margs)) ∈ˢ
        P.app C M(carrier m)(TupleTowers.tupW C M(u m)iv))cmem' _ index_eq) _ hvalue).
Qed.
End Payload.
End PlainCaseThreeGraphFit.
Print Assumptions PlainCaseThreeGraphFit.checked.
