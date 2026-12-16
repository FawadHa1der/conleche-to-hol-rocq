(** Zero comparison without a closed scratch tier. The load, branch,
    and call proofs follow the corresponding AguaLLevel modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Arith.Wf_nat.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage
  AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
  AguaLFrontNameMeaning AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning
  AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
  AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode
  AguaLLevelCasesCode AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode
  AguaLRuntimeSequenceControl AguaLLevelLeqCode AguaLLevelRestSuccessor AguaLLevelOpenCases
  AguaLLevelOpenRest.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted
  AguaLArenaNameGraph AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLFrontNameMeaning
  AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
  AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelCombineCode
  AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode
  AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode
  AguaLRuntimeSequenceControl AguaLLevelLeqCode AguaLLevelRestSuccessor AguaLLevelOpenCases
  AguaLLevelOpenRest.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelOpenLeq.
Local Opaque invoke exec.

(** Adapted from [AguaLLevelLeqCalls]. *)
Theorem level_leq_rest p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelLeqRest s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_rest"[Binary BSub(Var 0)(Const(W 1));Var 1;Var 2;Var 3](Return[Var 10])s[sub(locals s 0)(W 1);locals s 1;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_rest_zero p fuel names levels s(sub(locals s 0)(W 1))(locals s 1)(locals s 2)(locals s 3)value values after NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_leq_right_zero p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelLeqRightNode s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat;8%nat;9%nat]"lv_node"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 2)Syntax.LZero values after NodeLookup(invariant_levels _ _ _ State)Zero Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;cbn[sourceLevelTag]in Tail.
 apply runtime_skip_branch in Tail;[|cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Offset;reflexivity].
 exact(level_leq_rest p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Tail).
Qed.

(** Adapted from [AguaLLevelLeqBody]. *)
Theorem level_leq_left_zero p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelLeqLeftNode s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(invariant_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag]in Tail.
 - assert(Selected:evalC(CAnd(Compare Eq(Var 4)(Const(W 0)))(Compare Ule(Const(W 4294967296))(Var 3)))(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Offset;reflexivity. }
   destruct(runtime_immediate_return p(exec p fuel)_ [Const(W 2)]levelLeqRightNode(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])[W 2]signal final Selected eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists[W 2];split;[exact Signal|exists(W 2);split;[reflexivity|]]].
   intros _ phi;reflexivity.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 1;lhs;rhs])(Syntax.LSucc child) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 2;lhs;rhs])(Syntax.LMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 3;lhs;rhs])(Syntax.LIMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_leq_right_zero p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 4;lhs;rhs])(Syntax.LParam name) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Tail).
Qed.
Theorem level_leq_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelLeqBody s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Run;destruct(eqb(locals s 0)(W 0))eqn:Budget.
 - assert(Selected:evalC(Compare Eq(Var 0)(Const(W 0)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Budget;reflexivity).
   destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 0)(Const(W 0)))[Const(W 0)]levelLeqLeftNode s[W 0]signal final Selected eq_refl Run)
   as[Signal Final].
   subst final;split;[apply runtime_growth_refl|exists[W 0];split;[exact Signal|exists(W 0);split;[reflexivity|]]].
   intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite Budget;reflexivity].
   exact(level_leq_left_zero p fuel names levels s value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero Offset Run).
Qed.

(** Adapted from [AguaLLevelLeqZero]. *)
Theorem level_leq_zero p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 forall fuel names levels,OpenLeq p fuel names levels.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup fuel;induction fuel as[fuel IH]using lt_wf_ind.
 intros names levels s budget input zero value returned final State Input Zero Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelLeq)in Run;[|exact LeqLookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelLeq)with levelLeqBody in Body.
 assert(Below:OpenBelow p fuel names levels).
 { intros smaller Less;exact(IH smaller(Nat.lt_trans _ _ _ Less(Nat.lt_succ_diag_r fuel))names levels). }
 destruct(level_leq_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;input;zero;W 4294967296]))value signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup Below State Input Zero eq_refl Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
Theorem level_leq_zero_below p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 forall bound names levels,OpenBelow p bound names levels.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup bound names levels fuel Less.
 exact(level_leq_zero p NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup fuel names levels).
Qed.
End AguaLLevelOpenLeq.
Print Assumptions
  AguaLLevelOpenLeq.level_leq_zero
  AguaLLevelOpenLeq.level_leq_zero_below.
