(** The actual forward comparison cannot reach the reverse comparison
    after a failed normalized structural zero test. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Arith.Wf_nat.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEquivForward.
Local Opaque invoke exec.
Theorem level_equiv_forward p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 2)(Syntax.Level_simplify value)->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->Syntax.Level_simplify value<>Syntax.LZero->
 step p(exec p fuel)levelEquivForward s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelEquivZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup State Closed Input Zero Nonzero Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lv_leq"[Const(W 10000);Var 2;Var 3;Const(W 4294967296)]_ s[W 10000;locals s 2;locals s 3;W 4294967296]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_leq_zero p NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup fuel names levels s(W 10000)(locals s 2)(locals s 3)(Syntax.Level_simplify value)values after State Closed Input Zero Call)
 as[Growth[reply[Values Sound]]].
 assert(NotTrue:reply<>W 2).
 { intro Accepted;apply(simplified_nonzero_not_zero value Nonzero);exact(Sound Accepted). }
 subst values.
 assert(Selected:evalC(Compare Ne(Var 4)(Const(W 2)))(setLocs after[4%nat][reply])=Ok true).
 { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite(proj2(eqb_false reply(W 2))NotTrue);reflexivity. }
 destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 4)(Const(W 2)))[Var 4]levelEquivReverse(setLocs after[4%nat][reply])[reply]signal final Selected eq_refl Tail)
 as[Signal Final].
 subst final;cbn[heap];split;[exact Growth|exists[reply];split;[exact Signal|exists reply;split;[reflexivity|]]].
 split;[intro Accepted;contradiction|intro Equiv;exfalso;exact(simplified_nonzero_not_equiv value Nonzero Equiv)].
Qed.
End AguaLLevelEquivForward.
Print Assumptions AguaLLevelEquivForward.level_equiv_forward.
