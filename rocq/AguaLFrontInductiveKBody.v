(** Actual expected-K expression views use the persistent memory readers. *)
From ConLeche Require Import ExportC ScanTypes.
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Arith.Wf_nat.
From ConLeche Require Import Syntax LevelCompare X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivForward AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero AguaLLevelEquivNormalized AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelEquivSimplify.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivForward AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero AguaLLevelEquivNormalized AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelEquivSimplify.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelReset AguaLFrontLevelMeaning AguaLArenaLevelGraph AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLLevelEquivZero AguaLFrontInductiveRecCheckCode AguaLFrontInductiveKCode AguaLFrontInductiveKDecision.
Import AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelReset AguaLFrontLevelMeaning AguaLArenaLevelGraph AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLLevelEquivZero AguaLFrontInductiveRecCheckCode AguaLFrontInductiveKCode AguaLFrontInductiveKDecision.
From ConLeche Require Import AguaLFrontInductiveKAllocate.
Import AguaLFrontInductiveKAllocate.
From ConLeche Require Import AguaLArenaExprObservation AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax AguaLArenaExprMeaningExtension AguaLFrontFullMemoryExprTable AguaLExprViewCode AguaLExprViewMeaning AguaLInductivePiResult AguaLFrontDeclRowMeaning AguaLFrontIdGet AguaLFrontInductiveKReset.
Import AguaLArenaExprObservation AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax AguaLArenaExprMeaningExtension AguaLFrontFullMemoryExprTable AguaLExprViewCode AguaLExprViewMeaning AguaLInductivePiResult AguaLFrontDeclRowMeaning AguaLFrontIdGet AguaLFrontInductiveKReset.
From ConLeche Require Import AguaLFrontInductiveKView.
Import AguaLFrontInductiveKView.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import AguaLFrontInductiveKPi AguaLFrontInductiveKInputs AguaLFrontInductiveCtorStored AguaLFrontInductiveExprVector.
Import AguaLFrontInductiveKPi AguaLFrontInductiveKInputs AguaLFrontInductiveCtorStored AguaLFrontInductiveExprVector.
Module AguaLFrontInductiveKBody.
Local Opaque invoke exec ld64 viKPi.
Theorem expected_k_body p fuel names levels graph s tys listed ctors signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->lookup p "e_view"=Some(exactExprView arenaTagTable)->lookup p "pi_result_d"=Some exactPiResult->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 KInputs levels(heap s)(locals s 0)(locals s 1)(locals s 2)(locals s 3)tys listed ctors->
 step p(exec p fuel)viKBody s=Ok(signal,final)->TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\signal=Returned[recKWord(ExportC.kExpected tys listed ctors)].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup PiLookup State Closed Observed[Count Bound ListedCount CtorCount FirstList Exprs FirstCtor]Run.
 destruct(eqb(locals s 1)(W 1))eqn:Single.
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite Single;reflexivity].
   rewrite Count in Single.
   pose proof(expected_k_count_one _ Bound Single)as TypeOne.
   destruct(singleton_length _ TypeOne)as[ty Types];subst tys.
   destruct(singleton_length listed ltac:(cbn[List.length]in ListedCount;exact ListedCount))as[ctorNames Listed];subst listed.
   destruct(FirstList ctorNames[]eq_refl)as[First FirstBound].
   cbn[step evalC evalCmp evalE evalBin bind]in Run.
   destruct(ld64(heap s)(tier0 70)(add(locals s 0)(W 4)))as[count|error]eqn:Read;cbn[bind]in Run;[|discriminate Run].
   pose proof(front_id_ld64 _ _ _ _ Read)as ReadCount;rewrite First in ReadCount;subst count.
   destruct(eqb(W(Z.of_nat(List.length ctorNames)))(W 1))eqn:Only;cbn[bind]in Run.
   + pose proof(expected_k_count_one _ FirstBound Only)as NameOne.
     destruct(singleton_length _ NameOne)as[name Names];subst ctorNames.
     cbn[List.concat app List.length]in CtorCount.
     destruct(singleton_length _ CtorCount)as[ctor Ctors];subst ctors.
     specialize(FirstCtor ctor[]eq_refl);specialize(FirstCtor 5%nat ltac:(lia)).
     cbn[CtorFieldStored ctorFieldValue ctorFieldOffset]in FirstCtor;destruct FirstCtor as[Fields FieldBound].
     specialize(Exprs 0%nat ty eq_refl);cbn[Z.of_nat]in Exprs;rewrite add_zero in Exprs.
     destruct(expected_k_pi p fuel names levels graph s(ScanTypes.ctorNumFields ctor)ty signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup PiLookup State Closed Observed Exprs Fields FieldBound Run)
     as[Frame[After Signal]].
     split;[exact Frame|split;[exact After|exact Signal]].
   + cbn[step evalArgs evalE bind]in Run;injection Run as Signal Final;subst signal final.
     split;[constructor;[apply word_store_refl|intros;reflexivity]|split;[exact State|]].
     rewrite(k_expected_not_single_ctor ty ctorNames ctors(expected_k_count_not_one _ Only));reflexivity.
 - assert(Test:evalC(Compare Ne(Var 1)(Const(W 1)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Single;reflexivity).
   destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 1)(Const(W 1)))[Const(W 1)]
    (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Var 0)(Const(W 4))))(Const(W 1)))(Return[Const(W 1)])Skip)viKPi)s[W 1]signal final Test eq_refl Run)as[Signal Final].
   subst signal final;split;[constructor;[apply word_store_refl|intros;reflexivity]|split;[exact State|]].
   rewrite Count in Single;rewrite(k_expected_not_single_type tys listed ctors(expected_k_count_not_one _ Single));reflexivity.
Qed.
End AguaLFrontInductiveKBody.
Print Assumptions AguaLFrontInductiveKBody.expected_k_body.
