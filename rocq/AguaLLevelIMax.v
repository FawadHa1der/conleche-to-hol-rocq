(** Complete original outer-imax comparison against zero under the explicit fuel induction. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMax.
Local Opaque invoke exec.
Theorem level_imax_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxBody s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(state_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])Syntax.LZero signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 1;lhs;rhs])(Syntax.LSucc child) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 2;lhs;rhs])(Syntax.LMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
 - rewrite runtime_true_branch in Tail;[|reflexivity].
   exact(level_imax_first_cases p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 3;lhs;rhs])(Syntax.LIMax a b)b signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input(proj2 Fields)Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 4;lhs;rhs])(Syntax.LParam name)signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Closed Input Zero Offset Tail).
Qed.
Theorem level_imax_zero p fuel names levels s budget input zero offset value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->offset=W 4294967296->
 invoke p(exec p fuel)"lv_imax"[budget;input;zero;offset]s=Ok(returned,final)->RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Lookup Below State Closed Input Zero Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelIMax)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelIMax)with levelIMaxBody in Body.
 destruct(level_imax_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;input;zero;offset]))value signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup(level_leq_zero_below_weaken p(Datatypes.S fuel)fuel names levels(Nat.le_succ_diag_r fuel)Below)State Closed Input Zero Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelIMax.
Print Assumptions AguaLLevelIMax.level_imax_zero.
