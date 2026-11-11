(** The actual runtime residual and the retained constructor datum have
    identical index vectors. This composes checked raw return syntax,
    source universe comparison, semantic model extension, and the exact
    positivity replacement/opening path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping FlatPosMono HoleMono HoleFrame FlatFieldTelescope
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerReplacementReading SourceFrame
  SourceDeclaration SourceModelExtension SourceRetainedResultIndices SourceFrozenResultIndices
  ParameterReading ParameterResultReading DeclaredCrestReading CtorReturn SpineModel ConstructorParameterFit IotaExecution SourceConstants.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRuntimeRetainedIndices.
Import BlockInstallation BlockPositivity OpenTyping FlatPositivityMono.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(ps:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi(length(ctxNames ctx))u ids params carrier).
Hypothesis types:forall cv,checkConstantVal ops env cv=ret tt->forall rho,
  WellDenoted cval env phi rho(cv_type cv) /\IsTy(interp cval env phi rho(cv_type cv)).
Variables(next:Env)(nextModel:EnvModel next).
Local Abbreviation nextval:=(em_cval nextModel).
Hypothesis extension:SourceModelExtension.Holds env cval next nextval.
Theorem reading:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->length ps=ctxNumParams ctx->
  forall source name m ni prop large ctor nf former out sorts recorded datum,
  checkSumCtor ops source env name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large ctor nf former=ret(out,sorts)->
  cv_lparams ctor=ctxLps ctx->m<length(ctxNames ctx)->InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m->
  ConstructorDataExtraction.DatumMatches ops env ctx holes(ctor,nf)recorded datum->
  SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest datum)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  forall theta ctorUs margs residual dep rho xs rest,
  length ctorUs=length(cv_lparams ctor)->length margs=ctxNumParams ctx+nf->length xs=nf->
  (forall n,In n(cv_lparams ctor)->Level_substFn theta(cv_lparams ctor)ctorUs n=phi n)->
  (forall a,In a margs->Scoped dep a)->
  IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some residual->
  map(fun a=>interp nextval next theta rho(readAt dep a))margs=ps++xs->
  SpineModel.TeleFit cval env phi rho(cv_type ctor)(ps++xs)rest->
  map(interp cval env phi(HoleMonotonicity.consList xs frame))(FlatBlockAccessibility.resultIndices ctx datum)=
  map(fun a=>interp nextval next theta rho(readAt dep a))(skipn(ctxNumParams ctx)(getAppArgs residual)).
Proof.
  intros p cvs holes hc hps source name m ni prop large ctor nf former out sorts recorded datum
    hctor hl hm hn hdatum hframe happ theta ctorUs margs residual dep rho xs rest hus hargslen hxs hag
    hsc hr hvalues hfit.
  pose proof(proj1(ConstructorParameterFit.checked_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor))as hchecked.
  destruct(SourceDeclaration.checked_scope _ _ _ hchecked)as[hlevels[hfree hbound]].
  destruct(SourceRetainedResultIndices.reading C M H env model phi ops ctx w u ids data base ps
    p cvs holes hc hps source name m ni prop large ctor nf former out sorts recorded datum
    hctor hl hm hn hdatum hframe happ)as[fields[body[hs[hh hretained]]]].
  etransitivity;[exact(hretained xs hxs)|].
  pose proof(SourceFrozenResultIndices.reading env model next nextModel extension theta phi(cv_lparams ctor)ctorUs
    (cv_type ctor)margs fields body residual dep name(map LParam(ctxLps ctx))(ctxNumParams ctx)rho
    hsc hfree hbound hlevels hus hag ltac:(rewrite hargslen;exact hs)hh hr
    (proj1(types ctor hchecked rho))rest ltac:(rewrite hvalues;exact hfit))as he.
  symmetry;etransitivity;[exact he|].
  rewrite hvalues.
  apply map_ext_in;intros a ha.
  assert(hfreeR:fvarRange(cv_type ctor)=0).
  { pose proof(SourceFrame.wscoped_range _ 0(SourceConstants.closed_scoped _ 0 hfree));lia. }
  destruct(ParameterTelescopeReading.stripPis_bounds(ctxNumParams ctx+nf)(cv_type ctor)fields body hs 0 0
    ltac:(lia)ltac:(lia))as[hbf hbb].
  assert(hain:In a(getAppArgs body)).
  { rewrite <-(firstn_skipn(ctxNumParams ctx)(getAppArgs body));apply in_or_app;right;exact ha. }
  pose proof(proj2(ParameterResultReading.args_bounds body 0(ctxNumParams ctx+nf)hbf ltac:(lia)a hain))as hab.
  apply(DeclaredConstructorReading.interp_range_ext cval env phi a(ctxNumParams ctx+nf)hab).
  intros i hi;change(HoleMonotonicity.consList(ps++xs)rho i=
    HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)i).
  rewrite FlatFieldTelescope.consList_append;apply ConstructorReturnReading.consList_low.
  rewrite length_app,hps,hxs;lia.
Qed.
End Indices.
End SourceRuntimeRetainedIndices.
Print Assumptions SourceRuntimeRetainedIndices.reading.
