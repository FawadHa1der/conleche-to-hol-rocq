(** Full constructor certificates recover the exact retained payload used
    by the constructed family. Accepted parameter comparison, runtime
    parameter comparison and the actual positivity field walk are combined
    here; the major value may be the proof point. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenTyping HoleMono HoleFrame FlatBlockAccess FlatBlockValues
  CtorDataExtraction FormerReplacementReading SourceClaims SourceFramedReading
  SourceDeclaration SourceComparisonValues SpineModel SourceTelescopeFrames
  FittedParameterEquality CertifiedTelescopeFields SourceConstructorPayloadDomains ConstructorParameterFit.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCertifiedPayload.
Import BlockInstallation BlockPositivity OpenTyping.
Section Payload.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(parameters:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation params:=(HoleMonotonicity.consList parameters base).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation carrier:=(AcceptedInductiveValues.carrier C M H cval env phi ctx w u ids params data).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params carrier).
Local Abbreviation rel:=(MemberHoleFrames.accRel C M H cval env phi w k u ids params).
Hypothesis equal:forall dep a b,opDefEq ops env dep a b=ret true->SourceClaims.DefEq env model phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env cv=ret tt->forall rho,
  WellDenoted cval env phi rho(cv_type cv) /\IsTy(interp cval env phi rho(cv_type cv)).
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Theorem fields:forall p cvs holes,blockNestCtx p cvs(Env_find env)=ret(ctx,holes)->
  forall source name ni prop large ctor nf former out sorts recorded datum,
  checkSumCtor ops source env name(ctxLps ctx)(ctxNumParams ctx)ni(ctxSort ctx)prop large ctor nf former=ret(out,sorts)->
  cv_lparams ctor=ctxLps ctx->ConstructorDataExtraction.DatumMatches ops env ctx holes(ctor,nf)recorded datum->
  SourceFramedReading.On env model phi rel(hiAt ctx 0)(FlatBlockAccessibility.datumCrest datum)->
  FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)frame->
  hasFvar(cv_type former)=false->bvarBound(cv_type former)=0->
  (forall rho,WellDenoted cval env phi rho(cv_type former) /\IsTy(interp cval env phi rho(cv_type former)))->
  forall pds pbody cds cbody fs leaf,
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type former)=Some(pds,pbody)->
  InductiveBlocks.stripPis(ctxNumParams ctx)(cv_type ctor)=Some(cds,cbody)->
  InductiveBlocks.stripPis nf cbody=Some(fs,leaf)->
  HoleMonotonicity.SpineFit cval env phi base pds parameters->
  forall ps xs rho rest,length ps=ctxNumParams ctx->length xs=nf->
  SpineModel.TeleFit cval env phi rho(cv_type ctor)(ps++xs)rest->
  Forall2 SourceComparisonValues.WeakEq ps parameters->
  ps=parameters /\
  HoleMonotonicity.SpineFit cval env phi frame(FlatBlockAccessibility.normalFields ctx datum)xs /\
  rest=interp cval env phi(HoleMonotonicity.consList xs params)leaf.
Proof.
  intros p cvs holes hc source name ni prop large ctor nf former out sorts recorded datum
    hctor hl hm hann happ hfree hbound htyped pds pbody cds cbody fs leaf hp hcp hfs hparams
    ps xs rho rest hps hxs hfit hcomp.
  pose proof(proj1(ConstructorParameterFit.checked_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctor))as hchecked.
  pose proof(proj2(proj2(SourceDeclaration.checked_scope _ _ _ hchecked)))as hclosed.
  pose proof(proj1(SourceTelescopeFrames.closed cval env phi(cv_type ctor)hclosed(ps++xs)rho base rest)hfit)as hbase.
  destruct(FittedParameterEquality.checked_constructor env model phi ops equal types source name(ctxLps ctx)(ctxNumParams ctx)
    ni(ctxSort ctx)prop large ctor nf former out sorts pds pbody cds cbody hctor hfree hbound htyped hp hcp
    base ps parameters xs rest hps hbase hparams hcomp)as[heq htail].
  assert(hnp:length parameters=ctxNumParams ctx)by(now rewrite <-heq).
  destruct(CertifiedTelescopeFields.fields cval env phi nf cbody fs leaf hfs xs params rest hxs htail)as[hraw hresult].
  split;[exact heq|split;[|exact hresult]].
  apply(proj2(SourceConstructorPayloadDomains.fits C M H env model phi ops ctx w u ids data base parameters normal
    p cvs holes hc hnp ctor nf recorded datum hchecked hl hm hann happ cds cbody fs leaf hcp hfs xs));exact hraw.
Qed.
End Payload.
End SourceCertifiedPayload.
Print Assumptions SourceCertifiedPayload.fields.
