(** Actual lv_cases_at composes both substitutions and normalization
    before invoking the recursive comparison on their real returned handles. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLLevelSubsimp
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAtRight.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubsimpCode AguaLLevelSubsimp
 AguaLLevelLeqZeroContract AguaLLevelCasesCode AguaLLevelCasesAtRight.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCasesAt.
Local Opaque invoke exec.
Theorem level_cases_at_body p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->
 LevelLeqZeroContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 2)value->RuntimeLevelRead levels(heap s)(locals s 3)Syntax.LZero->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 5)replacement->locals s 4=W 4294967296->
 step p(exec p fuel)levelCasesAtBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists returned,signal=Returned returned/\LevelZeroReply returned(Syntax.Level_simplify(sourceSubst name replacement value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Recursive State Closed Input Zero Target Replacement Offset Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_subsimp"[Var 2;Var 1;Var 5]_ s[locals s 2;locals s 1;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(level_subsimp p fuel names levels s(locals s 2)(locals s 1)(locals s 5)value name replacement values after
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup State Closed Input Target Replacement Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Zero)as RetainedZero.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Replacement)as RetainedReplacement.
 pose proof(runtime_growth_name _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedZero,RetainedReplacement,RetainedTarget,Tail;subst registers.
 destruct(level_cases_at_right p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][child])(Syntax.Level_simplify(sourceSubst name replacement value))name replacement signal final
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Recursive After Closed Read RetainedZero RetainedTarget RetainedReplacement Offset Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_cases_at p fuel names levels s budget parameter input zero offset replacement value name result returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->lookup p "lv_cases_at"=Some exactLevelCasesAt->
 LevelLeqZeroBelow p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)input value->RuntimeLevelRead levels(heap s)zero Syntax.LZero->FrontNameMeaning(heap s)parameter name->RuntimeLevelRead levels(heap s)replacement result->offset=W 4294967296->
 invoke p(exec p fuel)"lv_cases_at"[budget;parameter;input;zero;offset;replacement]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\LevelZeroReply returned(Syntax.Level_simplify(sourceSubst name result value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup Lookup Below State Closed Input Zero Target Replacement Offset Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelCasesAt)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelCasesAt)with levelCasesAtBody in Body.
 destruct(level_cases_at_body p fuel names levels(AguaL.State(heap s)(localsInit[budget;parameter;input;zero;offset;replacement]))value name result signal last
 NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup SubsimpLookup(Below fuel(Nat.lt_succ_diag_r fuel))State Closed Input Zero Target Replacement Offset Body)
 as[Growth[values[Signal Result]]].
 subst signal final;cbn[heap retVal]in Growth,Returned|-*;subst returned;split;assumption.
Qed.
End AguaLLevelCasesAt.
Print Assumptions AguaLLevelCasesAt.level_cases_at.
