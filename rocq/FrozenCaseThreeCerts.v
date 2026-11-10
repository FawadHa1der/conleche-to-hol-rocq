(** Executed certificates in any later environment fit the original
    constructor signature in the frozen declaration model. The transfer
    follows actual model extension and universe substitution; no old checker
    run is replayed against changed constants, tables or capabilities. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall OpenTyping
  SourceClaims SourceContext SourceConstants SourceLevelSupport SourceIotaCertificates
  SourceCaseThreeCerts FrozenTelescopeFit SourceModelExtension IotaExecution SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module FrozenCaseThreeCerts.
Import BlockInstallation OpenTyping.
Section Certificates.
Context{V:Type}{ST:SetTheory V}.
Variables(source:Env)(old:EnvModel source)(next:Env)(model:EnvModel next).
Local Abbreviation oldval:=(em_cval old).
Local Abbreviation cval:=(em_cval model).
Hypothesis extension:SourceModelExtension.Holds source oldval next cval.
Variables(phi:Name->nat)(ops:CheckerOps)(d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation Good:=(SourceIotaCertificates.Good next model phi d gamma rho).
Hypothesis infer_calls:forall e T,opInfer ops next d e=ret T->SourceClaims.Full next model phi d e T.
Hypothesis equal_calls:forall a b,opDefEq ops next d a b=ret true->SourceClaims.DefEq next model phi d a b.
Theorem stored:forall mode recval mi rp rule ctorName ctor np nf us ctorUs args margs,
  verifiedChecks mode=true->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops next d recval mi rp rule ctor us ctorUs args margs=ret true->
  Env_find source ctorName=Some(CICtor ctor np nf)->length ctorUs=length(cv_lparams ctor)->
  SourceConstants.ClosedWithParams(cv_lparams ctor)(cv_type ctor)->
  length gamma=d->Sat cval next phi gamma rho->Forall Good margs->
  SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))=true->
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some residual /\
    SpineModel.TeleFit oldval source(Level_substFn phi(cv_lparams ctor)ctorUs)rho(cv_type ctor)
      (map(fun a=>interp cval next phi rho(readAt d a))margs)rest /\
    Good residual /\WellDenoted cval next phi rho(readAt d residual) /\
    IsTy(interp cval next phi rho(readAt d residual)) /\
    WellDenoted cval next phi rho(readAt d(mkAppN(EConst ctorName ctorUs)margs)) /\
    interp cval next phi rho(readAt d(mkAppN(EConst ctorName ctorUs)margs)) ∈ˢ interp cval next phi rho(readAt d residual).
Proof.
  intros mode recval mi rp rule ctorName ctor np nf us ctorUs args margs
    hm hcase hrun hf hu hc hd hs hargs har.
  pose proof(SourceModelExtension.lookup source oldval next cval extension ctorName(CICtor ctor np nf)hf)as hnext.
  destruct(SourceCaseThreeCerts.fire next model phi ops d gamma rho infer_calls equal_calls
    mode recval mi rp rule ctorName ctor np nf us ctorUs args margs hm hcase hrun hnext hu hc hd hs hargs har)
    as[residual[rest[hres[hfit hrest]]]].
  exists residual,rest;split;[exact hres|split;[|exact hrest]].
  apply(proj1(FrozenTelescopeFit.instance source oldval next cval extension(em_cval_congr model)
    _ (cv_type ctor)(cv_lparams ctor)ctorUs phi rho rest(proj1 hc)hu
    (proj1(SourceLevelSupport.raw_type source old ctorName(CICtor ctor np nf)hf hc _ rho))));exact hfit.
Qed.
End Certificates.
End FrozenCaseThreeCerts.
Print Assumptions FrozenCaseThreeCerts.stored.
