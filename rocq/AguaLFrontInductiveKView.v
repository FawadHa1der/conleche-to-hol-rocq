(** Actual expected-K expression views use the persistent memory readers. *)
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
From ConLeche Require Import AguaLFrontInductiveKAllocate.
Import AguaLFrontInductiveKAllocate.
From ConLeche Require Import AguaLArenaExprObservation AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax AguaLArenaExprMeaningExtension AguaLFrontFullMemoryExprTable AguaLExprViewCode AguaLExprViewMeaning AguaLInductivePiResult AguaLFrontDeclRowMeaning AguaLFrontIdGet AguaLFrontInductiveKReset.
Import AguaLArenaExprObservation AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax AguaLArenaExprMeaningExtension AguaLFrontFullMemoryExprTable AguaLExprViewCode AguaLExprViewMeaning AguaLInductivePiResult AguaLFrontDeclRowMeaning AguaLFrontIdGet AguaLFrontInductiveKReset.
From ConLeche Require Import AguaLFrontInductiveKSort.
Import AguaLFrontInductiveKSort.
Module AguaLFrontInductiveKView.
Local Opaque invoke exec ld64.
Definition expectedKResult fields value:=match value with Syntax.ESort level=>Some(expectedKSort fields level)|_=>None end.
Theorem expected_k_view p fuel names levels graph nf lf s fields value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->lookup p "lv_dist1"=Some exactLevelDist1->lookup p "lv_dist2"=Some exactLevelDist2->lookup p "lv_imax_r"=Some exactLevelIMaxRight->lookup p "lv_imax_l"=Some exactLevelIMaxLeft->lookup p "lv_imax"=Some exactLevelIMax->lookup p "lv_leq"=Some exactLevelLeq->lookup p "lv_rest"=Some exactLevelRest->lookup p "lv_eq"=Some exactLevelEqual->lookup p "lv_equiv"=Some exactLevelEquiv->lookup p "e_view"=Some(exactExprView arenaTagTable)->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->ExprObserved graph(heap s)->FullMemoryExprMeaning levels graph(heap s)nf lf(locals s 5)value->
 readWord(heap s)(tier0 70)(add(readWord(heap s)(tier0 71)(locals s 3))(W 4))=W(Z.of_nat fields)->Z.of_nat fields<wordModulus->
 step p(exec p fuel)viKView s=Ok(signal,final)->TemporaryLevelFrame(heap s)(heap final)/\NameLevelState names levels(heap final)/\signal=Returned[recKWord(expectedKResult fields value)].
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup ViewLookup State Closed Observed Input Fields Bound Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat;7%nat;8%nat;9%nat]"e_view"[Var 5]_ s[locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(expr_view_meaning p fuel(denoteMemorySyntaxName(heap s)nf)(denoteSyntaxLevel(denoteMemorySyntaxName(heap s)nf)levels lf)(denoteMemoryUniverseList levels(heap s)nf lf)graph s(locals s 5)value values after ViewLookup Observed Input Call)
 as[After[a[b[c[Values Payload]]]]];subst after values.
 destruct value as[index|index ty|level|name universes|left right|ty body|ty body|ty val body|literal|index expr];cbn[sourceTag SourcePayload expectedKResult]in Tail,Payload|-*.
 all:try(solve[
  match type of Tail with step _ _ _ ?st=_=>
  destruct(expected_k_nonsort p(exec p fuel)st signal final ltac:(cbn[setLocs setLoc locals Nat.eqb hd tl];intro Bad;apply(f_equal U)in Bad;discriminate Bad)Tail)as[Final Signal] end;
  subst final;split;[constructor;[apply word_store_refl|intros;reflexivity]|split;[exact State|exact Signal]]]).
 apply(expected_k_sort p fuel names levels(setLocs s[6%nat;7%nat;8%nat;9%nat][W 2;a;b;c])fields level signal final NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesAtLookup CasesLookup Dist1Lookup Dist2Lookup RightLookup LeftLookup IMaxLookup LeqLookup RestLookup EqualLookup EquivLookup State Closed eq_refl).
 - exists nf,lf;exact Payload.
 - exact Fields.
 - exact Bound.
 - exact Tail.
Qed.
Print Assumptions expected_k_view.

End AguaLFrontInductiveKView.
