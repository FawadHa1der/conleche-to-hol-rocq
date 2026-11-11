(** Actual full case-three certificates establish argument denotation.
    A fabricated proof major therefore needs only source frame/context/
    leaf information before this check; denotation is not inferred from
    the vacuous point branch of SourceClaims.Red. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall OpenTyping
  SourceClaims SourceConstants SourceIotaCertificates SourceCaseThreeCerts SourceComparisonValues SourceSpines SpineModel IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCaseThreeArguments.
Import BlockInstallation OpenTyping.
Section Arguments.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(dep:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation Good:=(SourceIotaCertificates.Good env model phi dep gamma rho).
Hypothesis infer:forall e T,opInfer ops env dep e=ret T->SourceClaims.Full env model phi dep e T.
Hypothesis equal:forall a b,opDefEq ops env dep a b=ret true->SourceClaims.DefEq env model phi dep a b.
Theorem ready:forall mode recval mi rp rule ctorName ctor np nf us ctorUs args margs,
  verifiedChecks mode=true->
  IotaExecution.iotaCase3 env rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env dep recval mi rp rule ctor us ctorUs args margs=ret true->
  Env_find env ctorName=Some(CICtor ctor np nf)->length ctorUs=length(cv_lparams ctor)->
  SourceConstants.ClosedWithParams(cv_lparams ctor)(cv_type ctor)->
  length gamma=dep->Sat cval env phi gamma rho->Forall Good margs->
  SpineModel.teleArity(length margs)(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))=true->
  Forall(SourceComparisonValues.Ready env model phi dep gamma rho)margs.
Proof.
  intros mode recval mi rp rule ctorName ctor np nf us ctorUs args margs hm hcase hr hf hu hc hg hs hargs ha.
  destruct(SourceCaseThreeCerts.fire env model phi ops dep gamma rho infer equal
    mode recval mi rp rule ctorName ctor np nf us ctorUs args margs hm hcase hr hf hu hc hg hs hargs ha)
    as[residual[rest[hres[hfit[hgood[hwt[ht[hw hmem]]]]]]]].
  rewrite SourceSpines.reading in hw.
  pose proof(proj1(proj2(SpineModel.wellDenoted_spine_inv cval env phi _ _ _ hw)))as hwd.
  rewrite Forall_map in hwd;apply Forall_forall;intros a hin;split.
  - exact(proj1(Forall_forall _ _)hargs a hin).
  - exact(proj1(Forall_forall _ _)hwd a hin).
Qed.
End Arguments.
End SourceCaseThreeArguments.
Print Assumptions SourceCaseThreeArguments.ready.
