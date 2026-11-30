(** Actual expected-K execution through its physical level operations. *)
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
Module AguaLFrontInductiveKReset.
Local Opaque invoke exec.
Theorem expected_k_reset p fuel names levels s fields value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->FrontLevelMeaning levels(heap s)(locals s 7)value->
 readWord(heap s)(tier0 70)(add(locals s 10)(W 4))=W(Z.of_nat fields)->Z.of_nat fields<wordModulus->
 step p(exec p fuel)viKReset s=Ok(signal,final)->TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\signal=Returned[recKWord(Some(expectedKSort fields value))].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup State Closed Input Fields Bound Run.
 destruct(temporary_level_reset_step p(exec p fuel)viKAllocate s signal final Run)as[ResetBound Tail].
 pose proof(temporary_level_reset_shared _ _ _ State)as AfterReset.
 pose proof(temporary_level_reset_front _ _ _ _ _ State Input)as ResetInput.
 assert(ResetFields:readWord(temporaryLevelReset(heap s))(tier0 70)(add(locals s 10)(W 4))=W(Z.of_nat fields)).
 { rewrite(temporary_level_frame_word _ _ 70 _ (temporary_level_reset_frame _))by(simpl;intuition discriminate);exact Fields. }
 destruct(expected_k_allocate p fuel names levels(setHeap s(temporaryLevelReset(heap s)))fields value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup AfterReset Closed ResetInput ResetFields Bound Tail)
 as[Growth Signal].
 split;[exact(temporary_level_frame_trans _ _ _ (temporary_level_reset_frame _) (runtime_growth_frame _ _ Growth))|].
 split;[exact(runtime_growth_shared _ _ _ _ AfterReset Growth)|exact Signal].
Qed.
End AguaLFrontInductiveKReset.
Print Assumptions AguaLFrontInductiveKReset.expected_k_reset.
