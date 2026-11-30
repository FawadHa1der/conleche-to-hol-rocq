(** Actual normalized structural equality either accepts exact source
    zero equivalence or reaches the proved nonaccepting forward fallback. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Arith.Wf_nat.
From ConLeche Require Import Syntax LevelCompare X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivForward AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivForward AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEquivNormalized.
Local Opaque invoke exec.
Theorem level_equiv_normalized p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 2)(Syntax.Level_simplify value)->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->
 step p(exec p fuel)levelEquivNormalized s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelEquivZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup State Closed Input Zero Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lv_eq"[Var 2;Var 3]_ s[locals s 2;locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_equal_zero p fuel levels s(locals s 2)(locals s 3)(Syntax.Level_simplify value)values after NodeLookup EqualLookup(state_levels _ _ _ State)Input Zero Call)
 as[After Values];subst after values.
 assert(Choice:Syntax.Level_simplify value=Syntax.LZero\/Syntax.Level_simplify value<>Syntax.LZero).
 { destruct(Syntax.Level_simplify value);[left;reflexivity|right;discriminate|right;discriminate|right;discriminate|right;discriminate]. }
 destruct Choice as[IsZero|Nonzero].
 - rewrite IsZero in Tail;cbn[zeroReply]in Tail.
   destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 4)(Const(W 0)))[Const(W 2)]levelEquivForward(setLocs s[4%nat][W 1])[W 2]signal final eq_refl eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists[W 2];split;[exact Signal|exists(W 2);split;[reflexivity|]]].
   split;[intro Accepted;apply(proj2(UniverseCompare.isEquiv_zero_iff value));exact IsZero|intro Equiv;reflexivity].
 - assert(Reply:zeroReply(Syntax.Level_simplify value)=W 0).
   { destruct(Syntax.Level_simplify value)eqn:Meaning;[exfalso;apply Nonzero;reflexivity|reflexivity|reflexivity|reflexivity|reflexivity]. }
   rewrite Reply in Tail;apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_equiv_forward p fuel names levels(setLocs s[4%nat][W 0])value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup State Closed Input Zero Nonzero Tail).
Qed.
End AguaLLevelEquivNormalized.
Print Assumptions AguaLLevelEquivNormalized.level_equiv_normalized.
