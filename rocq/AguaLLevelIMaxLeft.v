(** Complete actual lv_imax_l against zero. Its exact node dispatch chooses
    a verified distribution or the actual zero-right fallback. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls AguaLLevelIMaxLeftBranch.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeftCalls AguaLLevelIMaxLeftBranch.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxLeft.
Local Opaque invoke exec.
Theorem level_imax_left_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->LevelLeqZeroContract p fuel names levels->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Recursive State Closed Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(state_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])Syntax.LZero signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 1;lhs;rhs])(Syntax.LSucc child)signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 2;lhs;rhs])(Syntax.LMax a b)signal final NodeLookup RightLookup State Zero Tail).
 - rewrite runtime_true_branch in Tail;[|reflexivity].
   exact(level_imax_left_branch p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 3;lhs;rhs])a b signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Recursive State Closed(proj1 Fields)(proj2 Fields)Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 4;lhs;rhs])(Syntax.LParam name)signal final NodeLookup RightLookup State Zero Tail).
Qed.
Theorem level_imax_left_zero p fuel names levels s budget input zero offset value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->offset=W 4294967296->
 invoke p(exec p fuel)"lv_imax_l"[budget;input;zero;offset]s=Ok(returned,final)->RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Lookup Below State Closed Input Zero Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelIMaxLeft)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelIMaxLeft)with levelIMaxLeftBody in Body.
 destruct(level_imax_left_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;input;zero;offset]))value signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup(Below fuel(Nat.lt_succ_diag_r fuel))State Closed Input Zero Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelIMaxLeft.
Print Assumptions AguaLLevelIMaxLeft.level_imax_left_zero.
