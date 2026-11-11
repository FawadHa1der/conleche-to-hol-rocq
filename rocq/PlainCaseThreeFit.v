(** Actual case-three certificates fit the constructor's original checked
    telescope at the recursor universe valuation. The original environment
    need not contain the constructor: its type was checked there before
    installation. Later checks are transported semantically, never replayed
    against the old environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall BlockPositivity OpenTyping
  SourceClaims SourceContext SourceConstants SourceDeclaration SourceIotaCertificates SourceCaseThreeCerts
  SourceModelExtension FrozenTelescopeFit ConstructorParameterFit DeclaredTelescopeFit PlainFireUniverse
  IotaExecution SpineModel.
Import ListNotations.
Unset Implicit Arguments.
Module PlainCaseThreeFit.
Import BlockInstallation BlockPositivity OpenTyping.
Section Certificates.
Context{V:Type}{ST:SetTheory V}.
Variables(source:Env)(old:EnvModel source)(next:Env)(model:EnvModel next)(declOps:CheckerOps).
Local Abbreviation oldval:=(em_cval old).
Local Abbreviation cval:=(em_cval model).
Hypothesis extension:SourceModelExtension.Holds source oldval next cval.
Hypothesis checked_types:forall psi cv,checkConstantVal declOps source cv=ret tt->forall rho,
  WellDenoted oldval source psi rho(cv_type cv) /\IsTy(interp oldval source psi rho(cv_type cv)).
Variables(phi:Name->nat)(ops:CheckerOps)(d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation Good:=(SourceIotaCertificates.Good next model phi d gamma rho).
Hypothesis infer_calls:forall e T,opInfer ops next d e=ret T->SourceClaims.Full next model phi d e T.
Hypothesis equal_calls:forall a b,opDefEq ops next d a b=ret true->SourceClaims.DefEq next model phi d a b.
Theorem stored:forall source0 formerName lps np ni resSort prop large ctor nf former out sorts,
  checkSumCtor declOps source0 source formerName lps np ni resSort prop large ctor nf former=ret(out,sorts)->
  forall mode recval mi rp rule ctorName us ctorUs args margs,
  verifiedChecks mode=true->rr_fire rule=FirePlain->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops next d recval mi rp rule ctor us ctorUs args margs=ret true->
  Env_find next ctorName=Some(CICtor ctor np nf)->length ctorUs=length(cv_lparams ctor)->
  length us=length(cv_lparams recval)->(forall n,In n(cv_lparams ctor)->In n(cv_lparams recval))->
  length gamma=d->Sat cval next phi gamma rho->Forall Good margs->
  SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))=true->
  exists residual rest,
    IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some residual /\
    SpineModel.TeleFit oldval source(Level_substFn phi(cv_lparams recval)us)rho(cv_type ctor)
      (map(fun a=>interp cval next phi rho(readAt d a))margs)rest /\
    Good residual /\WellDenoted cval next phi rho(readAt d residual) /\
    IsTy(interp cval next phi rho(readAt d residual)) /\
    WellDenoted cval next phi rho(readAt d(mkAppN(EConst ctorName ctorUs)margs)) /\
    interp cval next phi rho(readAt d(mkAppN(EConst ctorName ctorUs)margs)) ∈ˢ interp cval next phi rho(readAt d residual).
Proof.
  intros source0 formerName lps np ni resSort prop large ctor nf former out sorts hc
    mode recval mi rp rule ctorName us ctorUs args margs hm hplain hcase hrun hlookup hlevels hrecLevels hnames hdepth hsat hargs harity.
  pose proof(proj1(ConstructorParameterFit.checked_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc))as hchecked.
  pose proof(SourceDeclaration.checked_scope _ _ _ hchecked)as hclosed.
  destruct(SourceCaseThreeCerts.fire next model phi ops d gamma rho infer_calls equal_calls
    mode recval mi rp rule ctorName ctor np nf us ctorUs args margs hm hcase hrun hlookup hlevels hclosed hdepth hsat hargs harity)
    as[residual[rest[hres[hfit hremaining]]]].
  assert(hold:SpineModel.TeleFit oldval source(Level_substFn phi(cv_lparams ctor)ctorUs)rho(cv_type ctor)
    (map(fun a=>interp cval next phi rho(readAt d a))margs)rest).
  { apply(proj1(FrozenTelescopeFit.instance source oldval next cval extension(em_cval_congr model)
      _ (cv_type ctor)(cv_lparams ctor)ctorUs phi rho rest(proj1 hclosed)hlevels
      (proj1(checked_types _ ctor hchecked rho))));exact hfit. }
  exists residual,rest;split;[exact hres|split;[|exact hremaining]].
  apply(proj1(DeclaredTelescopeFit.valuation source old(Level_substFn phi(cv_lparams ctor)ctorUs)
    (Level_substFn phi(cv_lparams recval)us)(cv_lparams ctor)
    (PlainFireUniverse.plain mode ops next d recval mi rp rule ctor us ctorUs args margs
      hm hplain hcase hrun hrecLevels hnames phi)_ (cv_type ctor)rho rest(proj1 hclosed)));exact hold.
Qed.
End Certificates.
End PlainCaseThreeFit.
Print Assumptions PlainCaseThreeFit.stored.
