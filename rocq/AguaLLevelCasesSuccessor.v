(** The original successor parameter case allocates the actual parameter
    and successor nodes, then calls lv_cases_at on that returned replacement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAt.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAt.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCasesSuccessor.
Local Opaque invoke exec.
Theorem level_cases_succ_compare p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)(Syntax.LSucc(Syntax.LParam name))->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesSuccCompare s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.Level_simplify(sourceSubst name(Syntax.LSucc(Syntax.LParam name))value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_cases_at"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5](Return[Var 6])s[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_cases_at p fuel names levels s(locals s 0)(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)value name(Syntax.LSucc(Syntax.LParam name))values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target Replacement Offset Call)
 as[Growth[reply[Values Sound]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap].
 split;[exact Growth|exists[reply];split;[reflexivity|exists reply;auto]].
Qed.
Theorem level_cases_succ_allocate p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)(Syntax.LParam name)->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesSuccAllocate s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.Level_simplify(sourceSubst name(Syntax.LSucc(Syntax.LParam name))value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target ParameterRead Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lh_mk"[Const(W 1);Var 5;Const(W 0)]_ s[W 1;locals s 5;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeSucc(locals s 5))(Syntax.LSucc(Syntax.LParam name)))by(exists(Syntax.LParam name);auto).
 destruct(runtime_allocate_meaning p fuel names levels s(NodeSucc(locals s 5))(Syntax.LSucc(Syntax.LParam name))values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(level_cases_succ_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])value name signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After Closed RetainedInput RetainedZero RetainedTarget Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_cases_parameter_allocate p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesParameterAllocate s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.Level_simplify(sourceSubst name(Syntax.LSucc(Syntax.LParam name))value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lh_mk"[Const(W 4);Var 1;Const(W 0)]_ s[W 4;locals s 1;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeParam(locals s 1))(Syntax.LParam name))by(exists name;auto).
 destruct(runtime_allocate_meaning p fuel names levels s(NodeParam(locals s 1))(Syntax.LParam name)values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(level_cases_succ_allocate p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])value name signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After Closed RetainedInput RetainedZero RetainedTarget Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
End AguaLLevelCasesSuccessor.
Print Assumptions AguaLLevelCasesSuccessor.level_cases_parameter_allocate.
