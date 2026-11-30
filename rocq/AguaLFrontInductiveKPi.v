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
Module AguaLFrontInductiveKPi.
Local Opaque invoke exec ld64.
Theorem expected_k_pi p fuel names levels graph s fields value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->lookup p "e_view"=Some(exactExprView arenaTagTable)->lookup p "pi_result_d"=Some exactPiResult->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 FullExpressionReadback levels(heap s)(readWord(heap s)(tier0 71)(locals s 2))value->
 readWord(heap s)(tier0 70)(add(readWord(heap s)(tier0 71)(locals s 3))(W 4))=W(Z.of_nat fields)->Z.of_nat fields<wordModulus->
 step p(exec p fuel)viKPi s=Ok(signal,final)->TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\signal=Returned[recKWord(expectedKResult fields(ExportC.piResult value))].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup PiLookup State Closed Observed[nf[lf[ef Input]]]Fields Bound Run.
 unfold viKPi in Run;cbn[step evalArgs evalE bind]in Run.
 destruct(ld64(heap s)(tier0 71)(locals s 2))as[input|error]eqn:Read;cbn[bind]in Run;[|discriminate Run].
 pose proof(front_id_ld64 _ _ _ _ Read)as InputWord;rewrite InputWord in Input.
 destruct(invoke p(exec p fuel)"pi_result_d"[locals s 4;input]s)as[[values after]|error]eqn:Call;cbn[bind]in Run;[|discriminate Run].
 pose proof(full_memory_expr_readback levels graph(heap s)nf lf ef input value Observed Input)as Meaning.
 destruct(pi_result p fuel ViewLookup PiLookup(denoteMemorySyntaxName(heap s)nf)(denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nf)levels lf)(denoteMemoryUniverseList levels(heap s)nf lf)graph s(locals s 4)input value values after Observed Meaning Call)
 as[After[result[Values[Result Budget]]]];subst after values.
 exact(expected_k_view p fuel names levels graph nf lf(setLocs s[5%nat][result])fields(ExportC.piResult value)signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup State Closed Observed Result Fields Bound Run).
Qed.
Print Assumptions expected_k_pi.

End AguaLFrontInductiveKPi.
