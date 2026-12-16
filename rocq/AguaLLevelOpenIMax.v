(** Zero comparison without a closed scratch tier. The load, branch,
    and call proofs follow the corresponding AguaLLevel modules. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameGraph
  AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLTemporaryLevelCode
  AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
  AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxRightZero AguaLStage
  AguaLLevelDistributionCode AguaLLevelDistributionNested AguaLLevelZeroSemantics
  AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistribution AguaLRuntimeLevelView
  AguaLRuntimeSequenceControl AguaLFirstCallAccepted AguaLFrontNameMeaning AguaLLevelSubstCode
  AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelIMaxLeftCalls AguaLLevelOpenCases.
Import ListNotations X64Words AguaL AguaLArenaNameGraph AguaLArenaNameLevelInvariant
  AguaLArenaHandleTagTable AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning
  AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn AguaLLevelLeqZeroContract
  AguaLLevelIMaxCode AguaLLevelIMaxRightZero AguaLStage AguaLLevelDistributionCode
  AguaLLevelDistributionNested AguaLLevelZeroSemantics AguaLLevelCombineCode
  AguaLLevelSimplifyCode AguaLLevelDistribution AguaLRuntimeLevelView
  AguaLRuntimeSequenceControl AguaLFirstCallAccepted AguaLFrontNameMeaning AguaLLevelSubstCode
  AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelIMaxLeftCalls AguaLLevelOpenCases.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelOpenIMax.
Local Opaque invoke exec.

(** Adapted from [AguaLLevelIMaxLeftCalls]. *)
Theorem level_imax_left_compare p fuel names levels s value signal final:
 OpenLeq p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 10)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros Recursive State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_leq"[Var 0;Var 10;Var 2;Var 3](Return[Var 10])s[locals s 0;locals s 10;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 rewrite Offset in Call.
 destruct(Recursive s(locals s 0)(locals s 10)(locals s 2)value values after State Input Zero Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.

(** Adapted from [AguaLLevelIMaxLeftNested]. *)
Theorem level_imax_left_nested p fuel names levels s a x y signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_dist1"=Some exactLevelDist1->OpenLeq p fuel names levels->
 NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 9)y->RuntimeLevelRead levels(heap s)(locals s 6)(Syntax.LIMax x y)->
 RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftNested s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LIMax x y)).
Proof.
 intros AllocLookup Lookup Recursive State A Y XY Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_dist1"[Var 5;Var 9;Var 6]_ s[locals s 5;locals s 9;locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_dist1_invariant p fuel names levels s(locals s 5)(locals s 9)(locals s 6)a y(Syntax.LIMax x y)values after AllocLookup Lookup State A Y XY Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedZero,Tail;subst registers.
 destruct(level_imax_left_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[10%nat][child])(Syntax.LMax(Syntax.LIMax a y)(Syntax.LIMax x y))signal final Recursive After Read RetainedZero Offset Tail)
 as[Second[returned[Signal[reply[Values Sound]]]]].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists reply;split;[exact Values|]]].
 intro Accepted;apply level_zero_nested;exact(Sound Accepted).
Qed.

(** Adapted from [AguaLLevelIMaxLeftMaximum]. *)
Theorem level_imax_left_maximum p fuel names levels s a x y signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist2"=Some exactLevelDist2->OpenLeq p fuel names levels->
 NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 8)x->RuntimeLevelRead levels(heap s)(locals s 9)y->
 RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftMaximum s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LMax x y)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Lookup Recursive State A X Y Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat]"lv_dist2"[Var 5;Var 8;Var 9]_ s[locals s 5;locals s 8;locals s 9]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_dist2_invariant p fuel names levels s(locals s 5)(locals s 8)(locals s 9)a x y values after NodeLookup AllocLookup CombineLookup SimplifyLookup Lookup State A X Y Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared_invariant _ _ _ _ State First)as After.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Zero)as RetainedZero.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedZero,Tail;subst registers.
 destruct(level_imax_left_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[10%nat][child])(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a x)(Syntax.LIMax a y)))signal final Recursive After Read RetainedZero Offset Tail)
 as[Second[returned[Signal[reply[Values Sound]]]]].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists reply;split;[exact Values|]]].
 intro Accepted;apply level_zero_distribution;exact(Sound Accepted).
Qed.

(** Adapted from [AguaLLevelIMaxLeftBranch]. *)
Theorem level_imax_left_branch p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->OpenLeq p fuel names levels->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 5)a->RuntimeLevelRead levels(heap s)(locals s 6)b->
 RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)(Seq levelIMaxLeftBranch levelIMaxLeftFallback)s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.LIMax a b).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Recursive State A B Zero Offset Run.
 unfold levelIMaxLeftBranch in Run;rewrite runtime_sequence_associate in Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat;8%nat;9%nat]"lv_node"[Var 6]_ s[locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 6)b values after NodeLookup(invariant_levels _ _ _ State)B Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;rewrite runtime_sequence_associate in Tail.
 destruct b as[|child|x y|x y|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])(Syntax.LIMax a Syntax.LZero)signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 1;lhs;rhs])(Syntax.LIMax a(Syntax.LSucc child))signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   assert(Branch:forall result after,step p(exec p fuel)levelIMaxLeftMaximum(setLocs s[7%nat;8%nat;9%nat][W 2;lhs;rhs])=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LMax x y)))).
   { intros result after Branch.
     destruct(level_imax_left_maximum p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 2;lhs;rhs])a x y result after NodeLookup AllocLookup CombineLookup SimplifyLookup Dist2Lookup Recursive State A(proj1 Fields)(proj2 Fields)Zero Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 7)(Const(W 2)))levelIMaxLeftMaximum levelIMaxLeftFallback(setLocs s[7%nat;8%nat;9%nat][W 2;lhs;rhs])signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LMax x y)))eq_refl Branch Tail)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
 - assert(Branch:forall result after,step p(exec p fuel)levelIMaxLeftNested(setLocs s[7%nat;8%nat;9%nat][W 3;lhs;rhs])=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LIMax x y)))).
   { intros result after Branch.
     destruct(level_imax_left_nested p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 3;lhs;rhs])a x y result after AllocLookup Dist1Lookup Recursive State A(proj2 Fields)B Zero Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 7)(Const(W 3)))levelIMaxLeftNested _ (setLocs s[7%nat;8%nat;9%nat][W 3;lhs;rhs])signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned(Syntax.LIMax a(Syntax.LIMax x y)))eq_refl Branch Tail)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 4;lhs;rhs])(Syntax.LIMax a(Syntax.LParam name))signal final NodeLookup RightLookup State Zero Tail).
Qed.

(** Adapted from [AguaLLevelIMaxLeft]. *)
Theorem level_imax_left_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->OpenLeq p fuel names levels->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxLeftBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Recursive State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(invariant_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])Syntax.LZero signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 1;lhs;rhs])(Syntax.LSucc child)signal final NodeLookup RightLookup State Zero Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 2;lhs;rhs])(Syntax.LMax a b)signal final NodeLookup RightLookup State Zero Tail).
 - rewrite runtime_true_branch in Tail;[|reflexivity].
   exact(level_imax_left_branch p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 3;lhs;rhs])a b signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Recursive State(proj1 Fields)(proj2 Fields)Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_left_fallback_invariant p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 4;lhs;rhs])(Syntax.LParam name)signal final NodeLookup RightLookup State Zero Tail).
Qed.
Theorem level_imax_left_zero p fuel names levels s budget input zero offset value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->offset=W 4294967296->
 invoke p(exec p fuel)"lv_imax_l"[budget;input;zero;offset]s=Ok(returned,final)->RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup Lookup Below State Input Zero Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelIMaxLeft)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelIMaxLeft)with levelIMaxLeftBody in Body.
 destruct(level_imax_left_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;input;zero;offset]))value signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup(Below fuel(Nat.lt_succ_diag_r fuel))State Input Zero Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.

(** Adapted from [AguaLLevelIMaxCalls]. *)
Theorem level_imax_cases_call p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->FrontNameMeaning(heap s)(locals s 11)name->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxCasesCall s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Below State Input Zero Target Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[13%nat]"lv_cases"[Var 0;Var 11;Var 1;Var 2;Var 3](Return[Var 13])s[locals s 0;locals s 11;locals s 1;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_cases p fuel names levels s(locals s 0)(locals s 11)(locals s 1)(locals s 2)(locals s 3)value name values after NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Below State Input Zero Target Offset Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_imax_fallback p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxFallback s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[13%nat]"lv_imax_l"[Var 0;Var 1;Var 2;Var 3](Return[Var 13])s[locals s 0;locals s 1;locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_imax_left_zero p fuel names levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)value values after NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_imax_right_node p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxRightNode s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat;8%nat;9%nat]"lv_node"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 2)Syntax.LZero values after NodeLookup(invariant_levels _ _ _ State)Zero Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;cbn[sourceLevelTag]in Tail;apply runtime_skip_branch in Tail;[|reflexivity].
 exact(level_imax_fallback p fuel names levels(setLocs s[7%nat;8%nat;9%nat][W 0;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
Qed.

(** Adapted from [AguaLLevelIMaxFirst]. *)
Theorem level_imax_first_cases p fuel names levels s value child signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 6)child->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)(Seq levelIMaxFirstCases levelIMaxRightNode)s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Child Zero Offset Run.
 unfold levelIMaxFirstCases in Run;rewrite runtime_sequence_associate in Run.
 destruct(runtime_call_sequence p(exec p fuel)[10%nat;11%nat;12%nat]"lv_node"[Var 6]_ s[locals s 6]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 6)child values after NodeLookup(invariant_levels _ _ _ State)Child Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct child as[|c|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 0;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 1;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 2;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 3;lhs;rhs])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - assert(Branch:forall result after,step p(exec p fuel)levelIMaxCasesCall(setLocs s[10%nat;11%nat;12%nat][W 4;lhs;rhs])=Ok(result,after)->
    exists returned,result=Returned returned/\(RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned value)).
   { intros result after Branch.
     destruct(level_imax_cases_call p fuel names levels(setLocs s[10%nat;11%nat;12%nat][W 4;lhs;rhs])value name result after NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Below State Input Zero(proj1 Fields)Offset Branch)
     as[Growth[returned[Result Sound]]];exists returned;auto. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 10)(Const(W 4)))levelIMaxCasesCall levelIMaxRightNode(setLocs s[10%nat;11%nat;12%nat][W 4;lhs;rhs])signal final
    (fun after returned=>RuntimeLevelGrowth(heap s)(heap after)/\LevelZeroReply returned value)eq_refl Branch Tail)
   as[returned[Signal[Growth Sound]]];split;[exact Growth|exists returned;auto].
Qed.

(** Adapted from [AguaLLevelIMax]. *)
Theorem level_imax_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 1)value->RuntimeLevelRead levels(heap s)(locals s 2)Syntax.LZero->locals s 3=W 4294967296->
 step p(exec p fuel)levelIMaxBody s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat;5%nat;6%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)value values after NodeLookup(invariant_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 0;lhs;rhs])Syntax.LZero signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 1;lhs;rhs])(Syntax.LSucc child) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 2;lhs;rhs])(Syntax.LMax a b) signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
 - rewrite runtime_true_branch in Tail;[|reflexivity].
   exact(level_imax_first_cases p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 3;lhs;rhs])(Syntax.LIMax a b)b signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input(proj2 Fields)Zero Offset Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_imax_right_node p fuel names levels(setLocs s[4%nat;5%nat;6%nat][W 4;lhs;rhs])(Syntax.LParam name)signal final NodeLookup AllocLookup CombineLookup SimplifyLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Below State Input Zero Offset Tail).
Qed.
Theorem level_imax_zero p fuel names levels s budget input zero offset value returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->
 OpenBelow p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->offset=W 4294967296->
 invoke p(exec p fuel)"lv_imax"[budget;input;zero;offset]s=Ok(returned,final)->RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup Lookup Below State Input Zero Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelIMax)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelIMax)with levelIMaxBody in Body.
 destruct(level_imax_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;input;zero;offset]))value signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup(weaken p(Datatypes.S fuel)fuel names levels(Nat.le_succ_diag_r fuel)Below)State Input Zero Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelOpenIMax.
Print Assumptions
  AguaLLevelOpenIMax.level_imax_left_zero
  AguaLLevelOpenIMax.level_imax_zero.
