(** Original left-imax child-node dispatch: nested imax and max use their
    actual distribution branches; every other tag reaches the zero-right fallback. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls AguaLLevelIMaxLeftNested AguaLLevelIMaxLeftMaximum.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls AguaLLevelIMaxLeftNested AguaLLevelIMaxLeftMaximum.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxLeftBranch.
Local Opaque invoke exec.
Theorem level_imax_left_branch p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->LevelLeqZeroContract p fuel names levels->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 6)b->
 RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)(Seq levelIMaxLeftBranch levelIMaxLeftFallback)s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LIMax a b).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Recursive State Closed A B Zero Offset Run.
 unfold levelIMaxLeftBranch in Run;rewrite runtime_sequence_associate in Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat;8%nat;9%nat]"lv_node"[Var 6]_ s[locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 6)b values after NodeLookup(state_levels _ _ _ State)B Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;rewrite runtime_sequence_associate in Tail.
 destruct b as[|child|x y|x y|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])(Syntax.LIMax a Syntax.LZero)signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 1;lhs;rhs])(Syntax.LIMax a(Syntax.LSucc child))signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   assert(Branch:forall result after,step p(exec p fuel)levelIMaxLeftMaximum(setLocs s[7%nat;8%nat;9%nat][W 2;lhs;rhs])=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LMax x y)))).
   { intros result after Branch.
     destruct(level_imax_left_maximum p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 2;lhs;rhs])a x y result after NodeLookup AllocLookup CombineLookup SimplifyLookup Dist2Lookup Recursive State Closed A(proj1 Fields)(proj2 Fields)Zero Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 7)(Const(W 2)))levelIMaxLeftMaximum levelIMaxLeftFallback(setLocs s[7%nat;8%nat;9%nat][W 2;lhs;rhs])signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LMax x y)))eq_refl Branch Tail)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
 - assert(Branch:forall result after,step p(exec p fuel)levelIMaxLeftNested(setLocs s[7%nat;8%nat;9%nat][W 3;lhs;rhs])=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LIMax x y)))).
   { intros result after Branch.
     destruct(level_imax_left_nested p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 3;lhs;rhs])a x y result after AllocLookup Dist1Lookup Recursive State Closed A(proj2 Fields)B Zero Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 7)(Const(W 3)))levelIMaxLeftNested _ (setLocs s[7%nat;8%nat;9%nat][W 3;lhs;rhs])signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LIMax x y)))eq_refl Branch Tail)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 4;lhs;rhs])(Syntax.LIMax a(Syntax.LParam name))signal final NodeLookup RightLookup State Zero Tail).
Qed.
End AguaLLevelIMaxLeftBranch.
Print Assumptions AguaLLevelIMaxLeftBranch.level_imax_left_branch.
