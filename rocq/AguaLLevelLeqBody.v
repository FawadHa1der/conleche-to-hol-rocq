(** Original lv_leq head guards and actual node dispatch at offset zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelLeqBody.
Local Opaque invoke exec.
Theorem level_leq_left_zero p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelLeqLeftNode s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(state_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag]in Tail.
 - assert(Selected:evalC(CAnd(Compare Eq(Var 4)(Const(W 0)))(Compare Ule(Const(W 4294967296))(Var 3)))(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Offset;reflexivity. }
   destruct(runtime_immediate_return p(exec p fuel)_ [Const(W 2)]levelLeqRightNode(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])[W 2]signal final Selected eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists[W 2];split;[exact Signal|exists(W 2);split;[reflexivity|]]].
   intros _ phi;reflexivity.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 1;lhs;rhs])(Syntax.LSucc child) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 2;lhs;rhs])(Syntax.LMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 3;lhs;rhs])(Syntax.LIMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 4;lhs;rhs])(Syntax.LParam name) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Tail).
Qed.
Theorem level_leq_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelLeqBody s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Run;destruct(eqb(locals s 0)(W 0))eqn:Budget.
 - assert(Selected:evalC(Compare Eq(Var 0)(Const(W 0)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Budget;reflexivity).
   destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 0)(Const(W 0)))[Const(W 0)]levelLeqLeftNode s[W 0]signal final Selected eq_refl Run)
   as[Signal Final].
   subst final;split;[apply runtime_growth_refl|exists[W 0];split;[exact Signal|exists(W 0);split;[reflexivity|]]].
   intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite Budget;reflexivity].
   exact(level_leq_left_zero p fuel names levels s value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Closed Input Zero Offset Run).
Qed.
End AguaLLevelLeqBody.
Print Assumptions AguaLLevelLeqBody.level_leq_body.
