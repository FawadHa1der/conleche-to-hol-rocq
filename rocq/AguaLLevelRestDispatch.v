(** Complete original rest tag dispatch when the actual right node is zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelRestDispatch.
Local Opaque invoke exec.
Theorem level_rest_dispatch p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->
 LevelLeqZeroContract p fuel names levels->LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 locals s 4=W(sourceLevelTag value)->locals s 7=W 0->RuntimeLevelPayload levels(heap s)value(locals s 5)(locals s 6)->
 step p(exec p fuel)levelRestParams s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Recursive Below State Closed Input Zero Offset Tag ZeroTag Fields Run.
 destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tag,Fields.
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   exact(level_rest_late p fuel names levels s Syntax.LZero signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Closed Input Zero Offset ZeroTag Run).
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   assert(Selected:evalC(Compare Eq(Var 4)(Const(W 1)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Tag;reflexivity).
   assert(Branch:forall result after,step p(exec p fuel)levelRestLeftSuccBranch s=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned (Syntax.LSucc child))).
   { intros result after Branch.
     destruct(level_rest_successor p fuel names levels s child result after NodeLookup LeqLookup State(proj1 Fields)Zero Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 4)(Const(W 1)))levelRestLeftSuccBranch levelRestRightSucc s signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned (Syntax.LSucc child))Selected Branch Run)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   assert(Selected:evalC(Compare Eq(Var 4)(Const(W 2)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Tag;reflexivity).
   assert(Branch:forall result after,step p(exec p fuel)levelRestLeftMaxBranch s=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned (Syntax.LMax a b))).
   { intros result after Branch.
     destruct(level_rest_maximum p fuel names levels s a b result after Recursive State Closed(proj1 Fields)(proj2 Fields)Zero Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 4)(Const(W 2)))levelRestLeftMaxBranch levelRestRightMax s signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned (Syntax.LMax a b))Selected Branch Run)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   exact(level_rest_late p fuel names levels s(Syntax.LIMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Closed Input Zero Offset ZeroTag Run).
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   assert(Selected:evalC(CAnd(Compare Eq(Var 4)(Const(W 4)))(Compare Eq(Var 7)(Const(W 0))))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Tag,ZeroTag;reflexivity).
   destruct(runtime_immediate_return p(exec p fuel)_ [Const(W 1)]levelRestZeroParam s[W 1]signal final Selected eq_refl Run)as[Signal Final].
   subst final;split;[apply runtime_growth_refl|exists[W 1];split;[exact Signal|exists(W 1);split;[reflexivity|]]].
   intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
Qed.
End AguaLLevelRestDispatch.
Print Assumptions AguaLLevelRestDispatch.level_rest_dispatch.
