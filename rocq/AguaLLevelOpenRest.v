(** Zero comparison without a closed scratch tier. The load, branch,
    and call proofs follow the corresponding AguaLLevel modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted
  AguaLArenaNameGraph AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLFrontNameMeaning
  AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
  AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelCombineCode
  AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode
  AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode
  AguaLRuntimeSequenceControl AguaLLevelLeqCode AguaLLevelZeroSemantics
  AguaLLevelRestSuccessor AguaLLevelOpenCases AguaLLevelOpenIMax.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph
  AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLFrontNameMeaning
  AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth
  AguaLRuntimeLevelView AguaLRuntimeSelectedReturn AguaLLevelCombineCode
  AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode
  AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode
  AguaLRuntimeSequenceControl AguaLLevelLeqCode AguaLLevelZeroSemantics
  AguaLLevelRestSuccessor AguaLLevelOpenCases AguaLLevelOpenIMax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelOpenRest.
Local Opaque invoke exec.

(** Adapted from [AguaLLevelRestCalls]. *)
Theorem level_rest_imax p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestIMax s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_imax"[Var 0;Var 1;Var 2;Var 3](Return[Var 10])s[locals s 0;locals s 1;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_imax_zero p fuel names levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)value values after NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Input Zero Offset Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_rest_late p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->locals s 7=W 0->
 step p(exec p fuel)levelRestRightMax s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Input Zero Offset Tag Run.
 apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite Tag;reflexivity].
 apply runtime_skip_branch in Run.
 - exact(level_rest_imax p fuel names levels s value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Input Zero Offset Run).
 - cbn[evalC evalCmp evalE bind];rewrite Tag,Offset;destruct(eqb(locals s 4)(W 3));reflexivity.
Qed.

(** Adapted from [AguaLLevelRestMaximum]. *)
Theorem level_rest_max_second p fuel names levels s value signal final:
 OpenLeq p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 6)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestLeftMaxSecond s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Recursive State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 6;Var 2;Var 3](Return[Var 10])s[locals s 0;locals s 6;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]];rewrite Offset in Call.
 destruct(Recursive s(locals s 0)(locals s 6)(locals s 2)value values after State Input Zero Call)as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_rest_maximum p fuel names levels s a b signal final:
 OpenLeq p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 6)b->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestLeftMaxBranch s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LMax a b).
Proof.
 intros Recursive State A B Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 5;Var 2;Var 3]_ s[locals s 0;locals s 5;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]];rewrite Offset in Call.
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 0)(locals s 5)(locals s 2)a values after State A Zero Call)as[First[reply[Values Sound]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ B)as RetainedB.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,RetainedB,RetainedZero,Tail;subst registers.
 destruct(eqb reply(W 2))eqn:Reply.
 - apply eqb_spec in Reply;subst reply;apply runtime_skip_branch in Tail;[|reflexivity].
   destruct(level_rest_max_second p fuel names levels(setLocs(AguaL.State memory(locals s))[10%nat][W 2])b signal final Recursive After RetainedB RetainedZero Offset Tail)
   as[Second[returned[Signal[result[Returned AcceptedSound]]]]].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists result;split;[exact Returned|]]].
   intros Accepted phi;cbn[Syntax.Level_eval];rewrite(Sound eq_refl phi),(AcceptedSound Accepted phi);reflexivity.
 - assert(Selected:evalC(Compare Ne(Var 10)(Const(W 2)))(setLocs(AguaL.State memory(locals s))[10%nat][reply])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Reply;reflexivity. }
   destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 10)(Const(W 2)))[Var 10]levelRestLeftMaxSecond(setLocs(AguaL.State memory(locals s))[10%nat][reply])[reply]signal final Selected eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[exact First|exists[reply];split;[exact Signal|exists reply;split;[reflexivity|]]].
   intro Accepted;apply eqb_false in Reply;contradiction.
Qed.

(** Adapted from [AguaLLevelRestDispatch]. *)
Theorem level_rest_dispatch p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->
 OpenLeq p fuel names levels->OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 locals s 4=W(sourceLevelTag value)->locals s 7=W 0->RuntimeLevelPayload levels(heap s)value(locals s 5)(locals s 6)->
 step p(exec p fuel)levelRestParams s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Recursive Below State Input Zero Offset Tag ZeroTag Fields Run.
 destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tag,Fields.
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   exact(level_rest_late p fuel names levels s Syntax.LZero signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Input Zero Offset ZeroTag Run).
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   assert(Selected:evalC(Compare Eq(Var 4)(Const(W 1)))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Tag;reflexivity).
   assert(Branch:forall result after,step p(exec p fuel)levelRestLeftSuccBranch s=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned (Syntax.LSucc child))).
   { intros result after Branch.
     destruct(level_rest_successor_invariant p fuel names levels s child result after NodeLookup LeqLookup State(proj1 Fields)Zero Offset Branch)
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
     destruct(level_rest_maximum p fuel names levels s a b result after Recursive State(proj1 Fields)(proj2 Fields)Zero Offset Branch)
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
   exact(level_rest_late p fuel names levels s(Syntax.LIMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup Below State Input Zero Offset ZeroTag Run).
 - apply runtime_skip_branch in Run;[|cbn[evalC evalCmp evalE bind];rewrite ?Tag,?ZeroTag;reflexivity].
   assert(Selected:evalC(CAnd(Compare Eq(Var 4)(Const(W 4)))(Compare Eq(Var 7)(Const(W 0))))s=Ok true)by(cbn[evalC evalCmp evalE bind];rewrite Tag,ZeroTag;reflexivity).
   destruct(runtime_immediate_return p(exec p fuel)_ [Const(W 1)]levelRestZeroParam s[W 1]signal final Selected eq_refl Run)as[Signal Final].
   subst final;split;[apply runtime_growth_refl|exists[W 1];split;[exact Signal|exists(W 1);split;[reflexivity|]]].
   intro Impossible;apply(f_equal U)in Impossible;discriminate Impossible.
Qed.

(** Adapted from [AguaLLevelRest]. *)
Theorem level_rest_right_node p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->
 OpenLeq p fuel names levels->OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 locals s 4=W(sourceLevelTag value)->RuntimeLevelPayload levels(heap s)value(locals s 5)(locals s 6)->
 step p(exec p fuel)levelRestRightNode s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Recursive Below State Input Zero Offset Tag Fields Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat;8%nat;9%nat]"lv_node"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 2)Syntax.LZero values after NodeLookup(invariant_levels _ _ _ State)Zero Call)
 as[After[lhs[rhs[Values ZeroFields]]]].
 subst after values;cbn[sourceLevelTag]in Tail.
 exact(level_rest_dispatch p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Recursive Below State Input Zero Offset Tag eq_refl Fields Tail).
Qed.
Theorem level_rest_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->
 OpenLeq p fuel names levels->OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelRestBody s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Recursive Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(invariant_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values.
 exact(level_rest_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W(sourceLevelTag value);lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Recursive Below State Input Zero Offset eq_refl Fields Tail).
Qed.
Theorem level_rest_zero p fuel names levels s budget input zero offset value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->offset=W 4294967296->
 invoke p(exec p fuel)"lv_rest"[budget;input;zero;offset]s=Ok(returned,final)->RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup Lookup Below State Input Zero Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelRest)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelRest)with levelRestBody in Body.
 destruct(level_rest_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;input;zero;offset]))value signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup (Below fuel(Nat.lt_succ_diag_r fuel))(weaken p(Datatypes.S fuel)fuel names levels(Nat.le_succ_diag_r fuel)Below)State Input Zero Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelOpenRest.
Print Assumptions AguaLLevelOpenRest.level_rest_zero.
