(** Actual expected-K expression views use the persistent memory readers. *)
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
Module AguaLFrontInductiveKSort.
Local Opaque invoke exec ld64.
Theorem expected_k_nonsort p k s signal final:
 locals s 6<>W 2->step p k viKSort s=Ok(signal,final)->final=s/\signal=Returned[W 0].
Proof.
 intros Other Run.
 assert(Test:evalC(Compare Ne(Var 6)(Const(W 2)))s=Ok true).
 { cbn[evalC evalCmp evalE bind];rewrite(proj2(eqb_false _ _)Other);reflexivity. }
 destruct(runtime_immediate_return p k(Compare Ne(Var 6)(Const(W 2)))[Const(W 0)](Seq(Assign 10(Ld64 71(Var 3)))viKReset)s[W 0]signal final Test eq_refl Run)as[Signal Final];split;assumption.
Qed.
Theorem expected_k_sort p fuel names levels s fields value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->locals s 6=W 2->FrontLevelMeaning levels(heap s)(locals s 7)value->
 readWord(heap s)(tier0 70)(add(readWord(heap s)(tier0 71)(locals s 3))(W 4))=W(Z.of_nat fields)->Z.of_nat fields<wordModulus->
 step p(exec p fuel)viKSort s=Ok(signal,final)->TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\signal=Returned[recKWord(Some(expectedKSort fields value))].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup State Closed Tag Input Fields Bound Run.
 apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite Tag,eqb_refl;reflexivity].
 cbn[step evalE bind]in Run.
 destruct(ld64(heap s)(tier0 71)(locals s 3))as[pointer|error]eqn:Read;cbn[bind]in Run;[|discriminate Run].
 pose proof(front_id_ld64 _ _ _ _ Read)as Pointer.
 assert(Stored:readWord(heap s)(tier0 70)(add pointer(W 4))=W(Z.of_nat fields))by(rewrite <-Pointer;exact Fields).
 exact(expected_k_reset p fuel names levels(setLoc s 10 pointer)fields value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup State Closed Input Stored Bound Run).
Qed.
Print Assumptions expected_k_sort.

End AguaLFrontInductiveKSort.
