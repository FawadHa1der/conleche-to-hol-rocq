(** The actual case-three firing gate yields a fitted stored constructor
    telescope and membership in its exact residual result type. This covers
    proof-valued constructors: the certificate checks, rather than a
    nonpoint/injective constructor assumption, supply the argument fits. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants
  SourceSpines SourceIotaCertificates SourceIotaTeleFit SourceCertifiedConstant
  SourceCertifiedResidual SourceResidualType IotaExecution IotaRunFacts SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCaseThreeCerts.
Import BlockInstallation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Certificate.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)
  (d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cv:=(em_cval model).
Local Abbreviation Good:=(SourceIotaCertificates.Good env model phi d gamma rho).
Hypothesis infer_calls:forall e T,opInfer ops env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis equal_calls:forall a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem full:forall ctorName ctor np nf us margs,
  Env_find env ctorName=Some(CICtor ctor np nf)->length us=length(cv_lparams ctor)->
  SourceConstants.ClosedWithParams(cv_lparams ctor)(cv_type ctor)->
  length gamma=d->Sat cv env phi gamma rho->Forall Good margs->
  SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)us(cv_type ctor))=true->
  IotaExecution.iotaCertsFull ops env d(instantiateLevels(cv_lparams ctor)us(cv_type ctor))margs=ret true->
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)us(cv_type ctor))margs=Some residual /\
    SpineModel.TeleFit cv env phi rho(instantiateLevels(cv_lparams ctor)us(cv_type ctor))
      (map(fun a=>interp cv env phi rho(readAt d a))margs)rest /\
    Good residual /\WellDenoted cv env phi rho(readAt d residual) /\
    IsTy(interp cv env phi rho(readAt d residual)) /\
    WellDenoted cv env phi rho(readAt d(mkAppN(EConst ctorName us)margs)) /\
    interp cv env phi rho(readAt d(mkAppN(EConst ctorName us)margs)) ∈ˢ interp cv env phi rho(readAt d residual).
Proof.
  intros ctorName ctor np nf us margs hlookup hlevels hclosed hdepth hsat hargs harity hrun.
  set(T:=instantiateLevels(cv_lparams ctor)us(cv_type ctor))in *.
  destruct(SourceConstants.inst_closed _ _ _ hlevels hclosed)as[hfree hbound];fold T in hfree,hbound.
  assert(hread:readAt d T=T)by(unfold readAt;apply closeN_of_no_fvar;exact hfree).
  assert(hgood:Good T).
  { split;[exact(SourceConstants.closed_frame d T hfree hbound)|].
    destruct(SourceContext.ctx_nil_leaves cv env phi d gamma T hdepth(SourceConstants.closed_leaves T hfree))as[hctx hgr].
    exact(conj hctx(hgr rho hsat)). }
  assert(htyped:WellDenoted cv env phi rho T /\IsTy(interp cv env phi rho T) /\
    interp cv env phi rho(EConst ctorName us) ∈ˢ interp cv env phi rho T).
  { unfold T;rewrite instantiateLevels_defined by(exact(proj1 hclosed)||symmetry;exact hlevels).
    exact(@em_type_ok V ST env model ctorName(CICtor ctor np nf)hlookup phi rho us hlevels). }
  assert(hfit:SourceIotaCertificates.Fit env model phi d rho T margs).
  { apply(SourceIotaCertificates.run env model phi d gamma rho ops infer_calls equal_calls hsat T margs hrun hgood hargs).
    rewrite hread;exact(proj1 htyped). }
  destruct(SourceResidualType.fitted env model phi d gamma rho T margs hfit hgood hargs
    ltac:(rewrite hread;exact(proj1 htyped))ltac:(rewrite hread;exact(proj1(proj2 htyped))))
    as[residual[hres[hgoodres[hwres htres]]]].
  destruct(SourceCertifiedConstant.run env model phi ops d gamma rho infer_calls equal_calls
    ctorName(CICtor ctor np nf)us margs hlookup hlevels hclosed hdepth hsat hargs harity hrun)
    as[rest[htele[hwd hmem]]].
  assert(hhead:WellDenoted cv env phi rho(EConst ctorName us))by(exists(CICtor ctor np nf);auto).
  pose proof(SourceCertifiedResidual.fitted env model phi d gamma rho T margs hfit hgood hargs
    ltac:(rewrite hread;exact(proj1 htyped))(EConst ctorName us)residual hhead
    ltac:(rewrite hread;exact(proj2(proj2 htyped)))hres)as[hwd' hmem'].
  exists residual,rest;split;[exact hres|split;[exact htele|split;[exact hgoodres|split;[exact hwres|split;[exact htres|split;[exact hwd|]]]]]].
  rewrite SourceSpines.reading;change(readAt d(EConst ctorName us))with(EConst ctorName us);exact hmem'.
Qed.
Theorem fire:forall mode recval mi rp rule ctorName ctor np nf us ctorUs args margs,
  verifiedChecks mode=true->
  IotaExecution.iotaCase3 env rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env d recval mi rp rule ctor us ctorUs args margs=ret true->
  Env_find env ctorName=Some(CICtor ctor np nf)->length ctorUs=length(cv_lparams ctor)->
  SourceConstants.ClosedWithParams(cv_lparams ctor)(cv_type ctor)->
  length gamma=d->Sat cv env phi gamma rho->Forall Good margs->
  SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))=true->
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some residual /\
    SpineModel.TeleFit cv env phi rho(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))
      (map(fun a=>interp cv env phi rho(readAt d a))margs)rest /\
    Good residual /\WellDenoted cv env phi rho(readAt d residual) /\
    IsTy(interp cv env phi rho(readAt d residual)) /\
    WellDenoted cv env phi rho(readAt d(mkAppN(EConst ctorName ctorUs)margs)) /\
    interp cv env phi rho(readAt d(mkAppN(EConst ctorName ctorUs)margs)) ∈ˢ interp cv env phi rho(readAt d residual).
Proof.
  intros mode recval mi rp rule ctorName ctor np nf us ctorUs args margs hmode hcase hrun
    hlookup hlevels hclosed hdepth hsat hargs harity.
  destruct(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hmode hcase)as[hlevelsOk[hparams[hcert hidx]]].
  exact(full ctorName ctor np nf ctorUs margs hlookup hlevels hclosed hdepth hsat hargs harity hcert).
Qed.
End Certificate.
End SourceCaseThreeCerts.
Print Assumptions SourceCaseThreeCerts.fire.
