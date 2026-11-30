(** Actual left child parameter dispatch joins the real case call with
    the remaining original right-node/fallback execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxFirst.
Local Opaque invoke exec.
Theorem level_imax_first_cases p fuel names levels s value child signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 6)child->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)(Seq levelIMaxFirstCases levelIMaxRightNode)s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Child Zero Offset Run.
 unfold levelIMaxFirstCases in Run;rewrite runtime_sequence_associate in Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat;11%nat;12%nat]"lv_node"[Var 6]_ s[locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 6)child values after NodeLookup(state_levels _ _ _ State)Child Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct child as[|c|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 0;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 1;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 2;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 3;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - assert(Branch:forall result after,step p(exec p fuel)levelIMaxCasesCall(setLocs s[10%nat;11%nat;12%nat][W 4;lhs;rhs])=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned value)).
   { intros result after Branch.
     destruct(level_imax_cases_call p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 4;lhs;rhs])value name result after NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Below State Closed Input Zero(proj1 Fields)Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 10)(Const(W 4)))levelIMaxCasesCall levelIMaxRightNode(setLocs s[10%nat;11%nat;12%nat][W 4;lhs;rhs])signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned value)eq_refl Branch Tail)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
Qed.
End AguaLLevelIMaxFirst.
Print Assumptions AguaLLevelIMaxFirst.level_imax_first_cases.
