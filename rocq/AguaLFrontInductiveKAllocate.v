(** Actual expected-K execution through its physical level operations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Arith.Wf_nat.
From ConLeche Require Import Syntax LevelCompare X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivForward AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero AguaLLevelEquivNormalized AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelEquivSimplify.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubsimpCode AguaLLevelCasesCode AguaLLevelCases
 AguaLLevelDistributionCode AguaLLevelLeqZeroContract AguaLLevelIMaxCode AguaLLevelIMaxLeft AguaLLevelIMaxCalls AguaLRuntimeSequenceControl AguaLLevelIMaxFirst AguaLLevelIMax AguaLLevelLeqCode AguaLLevelRestCalls AguaLLevelRestSuccessor AguaLLevelRestMaximum AguaLLevelRestDispatch AguaLLevelRest AguaLLevelLeqCalls AguaLLevelLeqBody AguaLLevelLeqZero AguaLLevelEquivCode AguaLLevelEquivZeroContract AguaLLevelEquivForward AguaLLevelEqualCode AguaLLevelZeroMeaning AguaLLevelEqualZero AguaLLevelEquivNormalized AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelEquivSimplify.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelReset AguaLFrontLevelMeaning AguaLArenaLevelGraph AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLLevelEquivZero AguaLFrontInductiveRecCheckCode AguaLFrontInductiveKCode AguaLFrontInductiveKDecision.
Import AguaLArenaMemory AguaLWordStoreFrame AguaLTemporaryLevelMemory AguaLTemporaryLevelReset AguaLFrontLevelMeaning AguaLArenaLevelGraph AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLLevelEquivZero AguaLFrontInductiveRecCheckCode AguaLFrontInductiveKCode AguaLFrontInductiveKDecision.
From ConLeche Require Import AguaLFrontInductiveKCompare.
Import AguaLFrontInductiveKCompare.
Module AguaLFrontInductiveKAllocate.
Local Opaque invoke exec.
Theorem expected_k_allocate p fuel names levels s fields value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)(locals s 7)value->
 readWord(heap s)(tier0 70)(add(locals s 10)(W 4))=W(Z.of_nat fields)->Z.of_nat fields<wordModulus->
 step p(exec p fuel)viKAllocate s=Ok(signal,final)->RuntimeLevelGrowth(heap s)(heap final)/\signal=Returned[recKWord(Some(expectedKSort fields value))].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup State Closed Input Fields Bound Run.
 destruct(runtime_call_sequence p(exec p fuel)[9%nat]"lh_mk"[Const(W 0);Const(W 0);Const(W 0)]_ s[W 0;W 0;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_allocate_meaning p fuel names levels s NodeZero Syntax.LZero values after AllocLookup State eq_refl Call)
 as[Locals[Growth[After[zero[Values Zero]]]]];subst values.
 assert(InputAfter:RuntimeLevelRead levels(heap after)(locals after 7)value).
 { rewrite Locals;exact(runtime_growth_read _ _ _ _ State Growth _ _ Input). }
 assert(FieldsAfter:readWord(heap after)(tier0 70)(add(locals after 10)(W 4))=W(Z.of_nat fields)).
 { rewrite Locals;rewrite(temporary_level_frame_word _ _ 70 _ (runtime_growth_frame _ _ Growth))by(simpl;intuition discriminate);exact Fields. }
 destruct(expected_k_compare p fuel names levels(setLocs after[9%nat][zero])fields value signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup After Closed InputAfter Zero FieldsAfter Bound Tail)
 as[Later Signal];split;[exact(runtime_growth_trans _ _ _ Growth Later)|exact Signal].
Qed.
End AguaLFrontInductiveKAllocate.
Print Assumptions AguaLFrontInductiveKAllocate.expected_k_allocate.
