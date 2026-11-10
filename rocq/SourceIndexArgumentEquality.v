(** The actual case-three index comparisons identify semantic index
    arguments in their common fitted dependent telescope. No injectivity of
    the former's result type is assumed, including at proof universes. The
    telescope may be read in the original frozen constructor model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  OpenTyping SourceClaims SourceComparisonValues SourceIotaIndexReading IotaExecution
  SpineModel CertifiedTelescopeFields.
Unset Implicit Arguments.
Module SourceIndexArgumentEquality.
Import BlockInstallation OpenTyping.
Section Equality.
Context{V:Type}{ST:SetTheory V}.
Variables(next:Env)(model:EnvModel next)(phi:Name->nat)(ops:CheckerOps)
  (d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation Ready:=(SourceComparisonValues.Ready next model phi d gamma rho).
Local Abbreviation readValues:=(fun es=>map(fun e=>interp cval next phi rho(readAt d e))es).
Hypothesis equal:forall a b,opDefEq ops next d a b=ret true->SourceClaims.DefEq next model phi d a b.
Theorem checked:forall mi rp np T args idx residual,
  IotaExecution.piResidual T args=Some residual->
  length idx=mi-rp->length(skipn np(getAppArgs residual))=mi-rp->
  IotaExecution.iotaIndexOk ops next d mi rp np T args idx=ret true->
  Sat cval next phi gamma rho->Ready residual->Forall Ready idx->
  forall(oldval:Name->(Name->nat)->V)(old:Env)(psi:Name->nat)(base:nat->V)(telescope:Expr)left right,
  WellDenoted oldval old psi base telescope->
  SpineModel.TeleFit oldval old psi base telescope(readValues(skipn np(getAppArgs residual)))left->
  SpineModel.TeleFit oldval old psi base telescope(readValues idx)right->
  readValues(skipn np(getAppArgs residual))=readValues idx.
Proof.
  intros mi rp np T args idx residual hr hi hj hc hs hres hidx oldval old psi base telescope left right hw hl ht.
  pose proof(SourceIotaIndexReading.comparisons ops next d mi rp np T args idx residual hr hi hj hc)as hchecks.
  assert(convert:forall xs ys,Forall2(fun a b=>opDefEq ops next d a b=ret true)xs ys->
    Forall2(SourceClaims.DefEq next model phi d)xs ys).
  { intros xs ys checks;induction checks;[constructor|constructor;[apply equal;exact H|exact IHchecks]]. }
  assert(he:Forall2(SourceClaims.DefEq next model phi d)(skipn np(getAppArgs residual))idx).
  { exact(convert _ _ hchecks). }
  pose proof(SourceComparisonValues.rest next model phi d gamma rho(getAppArgs residual)np
    (SourceComparisonValues.args next model phi d gamma rho residual hres))as hready.
  pose proof(SourceComparisonValues.compared next model phi d gamma rho _ _ hs he hready hidx)as hvalues.
  exact(CertifiedTelescopeFields.arguments oldval old psi _ _ hvalues telescope base left right hw hl ht).
Qed.
End Equality.
End SourceIndexArgumentEquality.
Print Assumptions SourceIndexArgumentEquality.checked.
