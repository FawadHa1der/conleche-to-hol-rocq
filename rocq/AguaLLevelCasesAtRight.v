(** The original right-hand substitution/normalization preserves zero,
    while its actual memory growth retains the first normalized operand. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLLevelSubsimp
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAtCompare.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLLevelSubsimp
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAtCompare.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCasesAtRight.
Local Opaque invoke exec.
Theorem level_cases_at_right p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->
 LevelLeqZeroContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 6)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)replacement->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesAtRight s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Recursive State Closed Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[7%nat]"lv_subsimp"[Var 3;Var 1;Var 5]_ s[locals s 3;locals s 1;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_subsimp p fuel names levels s(locals s 3)(locals s 1)(locals s 5)Syntax.LZero name replacement values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup State Closed Zero Target Replacement Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Input)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct(level_cases_at_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[7%nat][child])value signal final Recursive After Closed Retained Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
End AguaLLevelCasesAtRight.
Print Assumptions AguaLLevelCasesAtRight.level_cases_at_right.
