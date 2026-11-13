(** The executed parameter comparison in every firing branch yields the
    weak value equalities consumed by the common typed telescope proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall OpenTyping
  SourceClaims SourceComparisonValues IotaExecution IotaRunFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceFireParameters.
Import BlockInstallation OpenTyping.
Section Comparison.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(theta:Name->nat)(ops:CheckerOps)
  (dep:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation read:=(fun a=>interp(em_cval model)env theta rho(readAt dep a)).
Local Abbreviation Ready:=(SourceComparisonValues.Ready env model theta dep gamma rho).
Hypothesis equal:forall a b,opDefEq ops env dep a b=ret true->SourceClaims.DefEq env model theta dep a b.
Theorem compared:forall mode cv mi rp rule ctor us ctorUs args margs,
  verifiedChecks mode=true->
  IotaExecution.iotaCase3 env rule ctor(fst(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env dep cv mi rp rule ctor us ctorUs args margs=ret true->
  Sat(em_cval model)env theta gamma rho->Forall Ready margs->
  Forall Ready(snd(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams ctor)args rp))->
  Forall2 SourceComparisonValues.WeakEq(firstn(rr_ctorParams rule)(map read margs))
    (map read(snd(IotaExecution.recFireComparands rule(cv_lparams cv)us(cv_lparams ctor)args rp))).
Proof.
  intros mode cv mi rp rule ctor us ctorUs args margs verified case3 fire satisfied ready expected.
  pose proof(proj1(proj2(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ fire verified case3)))as checked.
  pose proof(IotaExecution.defEqList_success _ _ _ _ _ checked)as comparisons.
  assert(convert:forall xs ys,Forall2(fun a b=>opDefEq ops env dep a b=ret true)xs ys->
    Forall2(SourceClaims.DefEq env model theta dep)xs ys).
  { intros xs ys all;induction all;[constructor|constructor;[exact(equal _ _ H)|exact IHall]]. }
  rewrite firstn_map;apply(SourceComparisonValues.compared env model theta dep gamma rho _ _ satisfied(convert _ _ comparisons)).
  - apply SourceComparisonValues.first;exact ready.
  - exact expected.
Qed.
End Comparison.
End SourceFireParameters.
Print Assumptions SourceFireParameters.compared.
