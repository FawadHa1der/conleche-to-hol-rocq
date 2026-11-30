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
From ConLeche Require Import AguaLFrontInductiveKBody.
Import AguaLFrontInductiveKBody.
Module AguaLFrontInductiveK.
Local Opaque invoke exec.
Theorem expected_k p fuel names levels graph s typeBase count exprBase output budget tys listed ctors returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->lookup p "e_view"=Some(exactExprView arenaTagTable)->lookup p "pi_result_d"=Some exactPiResult->lookup p "vi_k_expected"=Some exactViK->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->
 KInputs levels(heap s)typeBase count exprBase output tys listed ctors->
 invoke p(exec p fuel)"vi_k_expected"[typeBase;count;exprBase;output;budget]s=Ok(returned,final)->
 locals final=locals s/\TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\returned=[recKWord(ExportC.kExpected tys listed ctors)].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup PiLookup Lookup State Closed Observed Inputs Run.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Run)as Locals.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactViK)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactViK)with viKBody in Body.
 destruct(expected_k_body p fuel names levels graph(AguaL.State(heap s)(localsInit[typeBase;count;exprBase;output;budget]))tys listed ctors signal last NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup PiLookup State Closed Observed Inputs Body)
 as[Frame[After Signal]].
 subst signal final;cbn[retVal heap]in Returned,Frame,After|-*.
 split;[exact Locals|split;[exact Frame|split;[exact After|exact Returned]]].
Qed.
End AguaLFrontInductiveK.
Print Assumptions AguaLFrontInductiveK.expected_k.
