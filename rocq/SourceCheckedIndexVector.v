(** Actual firing comparisons identify the complete index vector in its
    checked dependent telescope. Both index fits come from the constructed
    family/recursor values; proof-valued indices are recovered by their
    common typed domains, not by tuple or former injectivity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall
  OpenTyping HoleMono SpineModel SourceClaims SourceComparisonValues SourceIndexArgumentEquality
  SourceFrozenResultIndices FittedParameterEquality SourceIotaCertificates IotaExecution IotaRunFacts CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckedIndexVector.
Import BlockInstallation OpenTyping.
Section Indices.
Context{V:Type}{ST:SetTheory V}.
Variables(source:Env)(old:EnvModel source)(psi:Name->nat)(base:nat->V)
  (next:Env)(model:EnvModel next)(theta:Name->nat)(ops:CheckerOps)(dep:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation oldval:=(em_cval old).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation vals:=(fun es=>map(fun a=>interp cval next theta rho(readAt dep a))es).
Local Abbreviation Ready:=(SourceComparisonValues.Ready next model theta dep gamma rho).
Hypothesis equal:forall a b,opDefEq ops next dep a b=ret true->SourceClaims.DefEq next model theta dep a b.
Theorem checked:forall mode recval mi rp rule ctor us ctorUs args margs residual np ni,
  verifiedChecks mode=true->rr_ctorParams rule=np->mi-rp=ni->mi<=length args->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops next dep recval mi rp rule ctor us ctorUs args margs=ret true->
  IotaExecution.piResidual(instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs=Some residual->
  length(skipn np(getAppArgs residual))=ni->
  Sat cval next theta gamma rho->Ready residual->Forall Ready args->
  forall former pds tail ids leaf parameters,
  InductiveBlocks.stripPis np former=Some(pds,tail)->
  InductiveBlocks.stripPis ni tail=Some(ids,leaf)->
  WellDenoted oldval source psi base former->
  HoleMonotonicity.SpineFit oldval source psi base pds parameters->
  HoleMonotonicity.SpineFit oldval source psi(HoleMonotonicity.consList parameters base)ids
    (vals(skipn np(getAppArgs residual)))->
  HoleMonotonicity.SpineFit oldval source psi(HoleMonotonicity.consList parameters base)ids
    (vals(skipn rp(firstn mi args)))->
  vals(skipn np(getAppArgs residual))=vals(skipn rp(firstn mi args)).
Proof.
  intros mode recval mi rp rule ctor us ctorUs args margs residual np ni hm hp hi hargs hcase hrun hres hlen
    hsat hready hargready former pds tail ids leaf parameters hparams hids hw hps hleft hright.
  destruct(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hm hcase)as[hu[hparam[hc hindices]]].
  rewrite hp in hindices.
  pose proof(FittedParameterEquality.fit_telescope oldval source psi np former pds tail hparams base parameters hps)as hparamfit.
  assert(hnp:length parameters=np).
  { rewrite(ConstructorReturnReading.spineFit_length V ST oldval source psi _ _ _ hps).
    exact(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hparams)). }
  pose proof(SourceFrozenResultIndices.fitted_leaf source old np former pds tail hparams psi base parameters _ hnp hw hparamfit)as hwtail.
  refine(SourceIndexArgumentEquality.checked next model theta ops dep gamma rho equal mi rp np
    (instantiateLevels(cv_lparams ctor)ctorUs(cv_type ctor))margs(skipn rp(firstn mi args))residual hres
    _ _ hindices hsat hready _ oldval source psi(HoleMonotonicity.consList parameters base)tail _ _ hwtail _ _).
  - rewrite length_skipn,length_firstn,Nat.min_l by exact hargs;reflexivity.
  - rewrite hlen;exact(eq_sym hi).
  - apply SourceComparisonValues.rest,SourceComparisonValues.first;exact hargready.
  - exact(FittedParameterEquality.fit_telescope oldval source psi ni tail ids leaf hids _ _ hleft).
  - exact(FittedParameterEquality.fit_telescope oldval source psi ni tail ids leaf hids _ _ hright).
Qed.
End Indices.
End SourceCheckedIndexVector.
Print Assumptions SourceCheckedIndexVector.checked.
