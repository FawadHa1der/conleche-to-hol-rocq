(** Executed index comparisons identify the stored dependent index vector,
    including erased proof components, from its actual graded domains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockParts BlockInstall
  OpenTyping HoleMono StoredLfpDatum SourceClaims SourceComparisonValues SourceIotaIndexReading
  IotaExecution IotaRunFacts CtorReturn.
Import ListNotations.
Unset Implicit Arguments.
Module StoredCaseThreeIndex.
Import BlockInstallation OpenTyping.
Section Indices.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(datum:StoredLfpDatum.Data V)(cval:Name->(Name->nat)->V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Local Abbreviation values:=(StoredLfpDatum.frozenValues datum).
Local Abbreviation frozen:=(StoredLfpDatum.frozenEnv datum).
Lemma fields_equal:forall fields psi frame w,
  StoredLfpDatum.FieldsOk C M H datum w psi frame fields->forall xs ys,
  HoleMonotonicity.SpineFit values frozen psi frame fields xs->
  HoleMonotonicity.SpineFit values frozen psi frame fields ys->
  Forall2 SourceComparisonValues.WeakEq xs ys->xs=ys.
Proof.
  induction fields as[|f fields ih];intros psi frame w graded[|x xs][|y ys]fitX fitY compared;
    try contradiction;try reflexivity.
  destruct graded as[denoted[typed[bounded rest]]];destruct fitX as[memX tailX];destruct fitY as[memY tailY].
  inversion compared as[|a b as' bs' head tail];subst.
  assert(same:x=y)by(exact(IsTy_eq_of_ne_pt typed memX memY head));subst y.
  f_equal;exact(ih psi(push x frame)w(rest x memX)xs ys tailX tailY tail).
Qed.
Variables(next:Env)(model:EnvModel next)(theta:Name->nat)(ops:CheckerOps)(dep:nat)(gamma:list Expr)(rho:nat->V).
Local Abbreviation read:=(fun a=>interp(em_cval model)next theta rho(readAt dep a)).
Local Abbreviation Ready:=(SourceComparisonValues.Ready next model theta dep gamma rho).
Hypothesis equal:forall a b,opDefEq ops next dep a b=ret true->SourceClaims.DefEq next model theta dep a b.
Theorem checked:forall psi frame c j fs,
  StoredLfpDatum.ParameterSat C M H datum psi frame->c<StoredLfpDatum.width datum->j<StoredLfpDatum.constructorCount datum c->
  HoleMonotonicity.SpineFit values frozen psi
    (StoredLfpDatum.frame C M H datum psi frame(StoredLfpDatum.carrier C M H datum psi frame))
    (StoredLfpDatum.fields datum psi c j)fs->
  forall runmode recval mi rp rule cv us ctorUs args margs residual np,
  verifiedChecks runmode=true->rr_ctorParams rule=np->mi<=length args->
  IotaExecution.iotaCase3 next rule cv
    (fst(IotaExecution.recFireComparands rule(cv_lparams recval)us(cv_lparams cv)args rp))=true->
  IotaExecution.fireCheck runmode ops next dep recval mi rp rule cv us ctorUs args margs=ret true->
  IotaExecution.piResidual(instantiateLevels(cv_lparams cv)ctorUs(cv_type cv))margs=Some residual->
  Sat(em_cval model)next theta gamma rho->Ready residual->Forall Ready args->
  map(interp values frozen psi(HoleMonotonicity.consList fs
    (StoredLfpDatum.frame C M H datum psi frame(StoredLfpDatum.carrier C M H datum psi frame))))
    (StoredLfpDatum.resultIndices datum psi c j)=map read(skipn np(getAppArgs residual))->
  HoleMonotonicity.SpineFit values frozen psi frame(StoredLfpDatum.indexFields datum c psi)
    (map read(skipn rp(firstn mi args)))->
  map(interp values frozen psi(HoleMonotonicity.consList fs
    (StoredLfpDatum.frame C M H datum psi frame(StoredLfpDatum.carrier C M H datum psi frame))))
    (StoredLfpDatum.resultIndices datum psi c j)=map read(skipn rp(firstn mi args)).
Proof.
  intros psi frame c j fs parameters member selected payload runmode recval mi rp rule cv us ctorUs args margs residual np
    verified params enough case3 fire residualRun satisfied residualReady ready retained expectedFit.
  pose proof(StoredLfpDatum.result_indices_fit C M H datum cval clause psi frame parameters c member j selected fs payload)as rawFit.
  pose proof(eq_ind _ (fun zs=>HoleMonotonicity.SpineFit values frozen psi frame(StoredLfpDatum.indexFields datum c psi)zs)rawFit _ retained)as actualFit.
  assert(expectedCount:length(skipn rp(firstn mi args))=mi-rp)by(rewrite length_skipn,length_firstn,Nat.min_l;[reflexivity|exact enough]).
  assert(actualCount:length(skipn np(getAppArgs residual))=mi-rp).
  { pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ actualFit)as actualLength.
    pose proof(ConstructorReturnReading.spineFit_length V ST _ _ _ _ _ _ expectedFit)as expectedLength.
    rewrite length_map in actualLength,expectedLength;rewrite <-expectedLength,expectedCount in actualLength;exact actualLength. }
  destruct(IotaRunFacts.fireCheck_success _ _ _ _ _ _ _ _ _ _ _ _ _ fire verified case3)as[levelCheck[paramCheck[certs indexCheck]]].
  rewrite params in indexCheck.
  pose proof(SourceIotaIndexReading.comparisons ops next dep mi rp np _ margs _ residual residualRun expectedCount actualCount indexCheck)as comparisons.
  assert(convert:forall xs ys,Forall2(fun a b=>opDefEq ops next dep a b=ret true)xs ys->
    Forall2(SourceClaims.DefEq next model theta dep)xs ys).
  { intros xs ys checked;induction checked;[constructor|constructor;[apply equal;exact H0|exact IHchecked]]. }
  pose proof(SourceComparisonValues.rest next model theta dep gamma rho(getAppArgs residual)np
    (SourceComparisonValues.args next model theta dep gamma rho residual residualReady))as leftReady.
  pose proof(SourceComparisonValues.rest next model theta dep gamma rho(firstn mi args)rp
    (SourceComparisonValues.first next model theta dep gamma rho args mi ready))as rightReady.
  pose proof(SourceComparisonValues.compared next model theta dep gamma rho _ _ satisfied(convert _ _ comparisons)leftReady rightReady)as compared.
  rewrite retained;apply(fields_equal(StoredLfpDatum.indexFields datum c psi)psi frame(StoredLfpDatum.indexLevel datum c psi)
    (proj1(StoredLfpDatum.indices_graded C M H datum cval clause psi frame parameters c member))
    _ _ actualFit expectedFit compared).
Qed.
End Indices.
End StoredCaseThreeIndex.
Print Assumptions StoredCaseThreeIndex.checked.
