(** Complete original lv_cases-to-zero refinement. The zero replacement
    is actually allocated, both real comparison replies are checked, and
    source parameter-case semantics joins the two successful branches. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesZero.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesZero.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCases.
Local Opaque invoke exec.
Theorem level_cases_body p fuel names levels s value name signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below State Closed Input Zero Target Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lh_mk"[Const(W 0);Const(W 0);Const(W 0)]_ s[W 0;W 0;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_allocate_meaning p fuel names levels s NodeZero Syntax.LZero values after AllocLookup State eq_refl Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Input)as RetainedInput.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_name _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedInput,RetainedZero,RetainedTarget,Tail;subst registers.
 destruct(level_cases_zero_compare p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])value name signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Below After Closed RetainedInput RetainedZero RetainedTarget Read Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_cases p fuel names levels s budget parameter input zero offset value name returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->lookup p "lv_cases"=Some exactLevelCases->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->offset=W 4294967296->
 invoke p(exec p fuel)"lv_cases"[budget;parameter;input;zero;offset]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned value.
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup Lookup Below State Closed Input Zero Target Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelCases)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelCases)with levelCasesBody in Body.
 destruct(level_cases_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;parameter;input;zero;offset]))value name signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup CasesLookup(level_leq_zero_below_weaken p(Datatypes.S fuel)fuel names levels(Nat.le_succ_diag_r fuel)Below)State Closed Input Zero Target Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelCases.
Print Assumptions AguaLLevelCases.level_cases.
