(** Actual full fire certificates recover the stored constructor telescope,
    grading and result membership, including proof-valued constructors.
    The type is the exact stored signature at the executed universe list;
    its closure comes from the source declaration invariant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants
  SourceSpines SourceIotaCertificates SourceIotaTeleFit IotaExecution SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCertifiedConstant.
Import BlockInstallation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Certificate.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)
  (d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cv:=(em_cval model).
Hypothesis infer_calls:forall e T,opInfer ops env d e=ret T->SourceClaims.Full env model phi d e T.
Hypothesis defeq_calls:forall a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem run:forall c ci us args,
  Env_find env c=Some ci->length us=length(cv_lparams(toConstantVal ci))->
  SourceConstants.ClosedWithParams(cv_lparams(toConstantVal ci))(cv_type(toConstantVal ci))->
  length gamma=d->Sat cv env phi gamma rho->
  Forall(SourceIotaCertificates.Good env model phi d gamma rho)args->
  SpineModel.teleArity(length args)(instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))=true->
  IotaExecution.iotaCertsFull ops env d
    (instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))args=ret true->
  exists rest,
    SpineModel.TeleFit cv env phi rho
      (instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))
      (map(fun a=>interp cv env phi rho(readAt d a))args)rest /\
    WellDenoted cv env phi rho(readAt d(mkAppN(EConst c us)args)) /\
    interp cv env phi rho(readAt d(mkAppN(EConst c us)args)) ∈ˢ rest.
Proof.
  intros c ci us args hf hu hc hgamma hs hargs har hr.
  set(T:=instantiateLevels(cv_lparams(toConstantVal ci))us(cv_type(toConstantVal ci)))in *.
  destruct(SourceConstants.inst_closed _ _ _ hu hc)as[hclosed hbound].
  fold T in hclosed,hbound.
  assert(hframe:Frame d T)by(exact(SourceConstants.closed_frame d T hclosed hbound)).
  assert(hgood:SourceIotaCertificates.Good env model phi d gamma rho T).
  { split;[exact hframe|].
    destruct(SourceContext.ctx_nil_leaves cv env phi d gamma T hgamma(SourceConstants.closed_leaves T hclosed))as[hctx hgr].
    exact(conj hctx(hgr rho hs)). }
  assert(hread:readAt d T=T)by(unfold readAt;apply closeN_of_no_fvar;exact hclosed).
  assert(hhead:WellDenoted cv env phi rho(EConst c us))by(exists ci;auto).
  assert(htyped:WellDenoted cv env phi rho T /\interp cv env phi rho(EConst c us) ∈ˢ interp cv env phi rho T).
  { unfold T;rewrite instantiateLevels_defined by(exact(proj1 hc)||symmetry;exact hu).
    destruct(@em_type_ok V ST env model c ci hf phi rho us hu)as[hw[ht hm]];auto. }
  pose proof(SourceIotaCertificates.run env model phi d gamma rho ops infer_calls defeq_calls hs
    T args hr hgood hargs ltac:(rewrite hread;exact(proj1 htyped)))as hfit.
  pose proof(SourceIotaCertificates.arguments env model phi d rho T args hfit)as hargswd.
  assert(hframes:Forall(Frame d)args).
  { eapply Forall_impl;[|exact hargs];intros a ha;exact(proj1 ha). }
  destruct(SourceIotaTeleFit.original env model phi d rho T args hfit hframe hframes har)as[rest htele].
  rewrite hread in htele;exists rest;split;[exact htele|].
  rewrite SourceSpines.reading;change(readAt d(EConst c us))with(EConst c us).
  apply(@SpineModel.wellDenoted_of_fit V ST cv env phi
    (map(readAt d)args)(EConst c us)rho rho T rest).
  - rewrite map_map;exact htele.
  - exact(proj1 htyped).
  - exact hhead.
  - exact(proj2 htyped).
  - apply Forall_map;exact hargswd.
Qed.
End Certificate.
End SourceCertifiedConstant.
Print Assumptions SourceCertifiedConstant.run.
