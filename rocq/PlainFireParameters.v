(** Executed case-three parameter checks identify the actual semantic
    parameter prefix when both prefixes fit the common checked telescope.
    Proof-valued arguments are compared by their typed domains, so no
    nonpoint-parameter premise is required. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockParts BlockInstall OpenTyping
  SourceClaims SourceComparisonValues IotaExecution IotaRunFacts HoleMono FittedParameterEquality.
Import ListNotations.
Unset Implicit Arguments.
Module PlainFireParameters.
Import BlockInstallation OpenTyping.
Section Parameters.
Context{V:Type}{ST:SetTheory V}.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)
  (d:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation Ready:=(SourceComparisonValues.Ready env model phi d gamma rho).
Local Abbreviation values:=(fun es=>map(fun e=>interp cval env phi rho(readAt d e))es).
Hypothesis equal_calls:forall a b,opDefEq ops env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Theorem compared:forall mode recval mi rp rule ctor us ctorUs args margs np,
  verifiedChecks mode=true->rr_fire rule=FirePlain->rr_ctorParams rule=np->
  IotaExecution.iotaCase3 env rule ctor(fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env d recval mi rp rule ctor us ctorUs args margs=ret true->
  Sat cval env phi gamma rho->Forall Ready args->Forall Ready margs->
  Forall2 SourceComparisonValues.WeakEq(firstn np(values margs))(firstn np(values args)).
Proof.
  intros mode recval mi rp rule ctor us ctorUs args margs np hm hf hp hcase hrun hs ha hma.
  pose proof(proj1(proj2(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hm hcase)))as hc.
  unfold IotaExecution.recFireComparands in hc;rewrite hf,hp in hc;cbn[snd]in hc.
  pose proof(IotaExecution.defEqList_success _ _ _ _ _ hc)as hchecks.
  assert(convert:forall xs ys,Forall2(fun a b=>opDefEq ops env d a b=ret true)xs ys->
    Forall2(SourceClaims.DefEq env model phi d)xs ys).
  { intros xs ys h;induction h;[constructor|constructor;[apply equal_calls;exact H|exact IHh]]. }
  pose proof(convert _ _ hchecks)as he.
  rewrite !firstn_map;apply(SourceComparisonValues.compared env model phi d gamma rho _ _ hs he).
  - apply SourceComparisonValues.first;exact hma.
  - apply SourceComparisonValues.first;exact ha.
Qed.
Theorem fitted:forall mode recval mi rp rule ctor us ctorUs args margs np,
  verifiedChecks mode=true->rr_fire rule=FirePlain->rr_ctorParams rule=np->
  IotaExecution.iotaCase3 env rule ctor(fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams ctor)args rp))=true->
  IotaExecution.fireCheck mode ops env d recval mi rp rule ctor us ctorUs args margs=ret true->
  Sat cval env phi gamma rho->Forall Ready args->Forall Ready margs->
  forall(oldval:Name->(Name->nat)->V)(old:Env)(psi:Name->nat)(base:nat->V)T pds body,
  InductiveBlocks.stripPis np T=Some(pds,body)->WellDenoted oldval old psi base T->
  HoleMonotonicity.SpineFit oldval old psi base pds(firstn np(values margs))->
  HoleMonotonicity.SpineFit oldval old psi base pds(firstn np(values args))->
  firstn np(values margs)=firstn np(values args).
Proof.
  intros mode recval mi rp rule ctor us ctorUs args margs np hm hf hp hcase hrun hs ha hma oldval old psi base T pds body ht hw hc hr.
  exact(FittedParameterEquality.arguments oldval old psi np T pds body base _ _ ht hw hc hr
    (compared mode recval mi rp rule ctor us ctorUs args margs np hm hf hp hcase hrun hs ha hma)).
Qed.
End Parameters.
End PlainFireParameters.
Print Assumptions PlainFireParameters.fitted.
