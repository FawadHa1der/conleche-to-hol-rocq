(** The original zero case short-circuits on its actual nontrue reply;
    a true reply is retained until the successor case establishes soundness. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLLevelZeroSemantics
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAt AguaLLevelCasesSuccessor.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLLevelZeroSemantics
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAt AguaLLevelCasesSuccessor.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCasesZero.
Local Opaque invoke exec.
Theorem level_cases_zero_compare p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)Syntax.LZero->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesZeroCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_cases_at"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]_ s[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_cases_at p fuel names levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)value name Syntax.LZero values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target Replacement Offset Call)
 as[First[reply[Values Sound]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(eqb reply(W 2))eqn:Reply.
 - apply eqb_spec in Reply;subst reply.
   apply runtime_skip_branch in Tail;[|reflexivity].
   destruct(level_cases_parameter_allocate p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][W 2])value name signal final
   NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After Closed RetainedInput RetainedZero RetainedTarget Offset Tail)
   as[Second[returned[Signal[result[Returned AcceptedSound]]]]].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exists returned;split;[exact Signal|exists result;split;[exact Returned|]]].
   intro Accepted;apply(level_zero_cases name value);[exact(Sound eq_refl)|exact(AcceptedSound Accepted)].
 - assert(Selected:evalC(Compare Ne(Var 6)(Const(W 2)))(setLocs(AguaL.State memory(locals s))[6%nat][reply])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Reply;reflexivity. }
   destruct(runtime_immediate_return p(exec p fuel)(Compare Ne(Var 6)(Const(W 2)))[Var 6]levelCasesParameterAllocate(setLocs(AguaL.State memory(locals s))[6%nat][reply])[reply]signal final Selected eq_refl Tail)
   as[Signal Final].
   subst final;cbn[heap];split;[exact First|exists[reply];split;[exact Signal|exists reply;split;[reflexivity|]]].
   intro Accepted;apply eqb_false in Reply;contradiction.
Qed.
End AguaLLevelCasesZero.
Print Assumptions AguaLLevelCasesZero.level_cases_zero_compare.
