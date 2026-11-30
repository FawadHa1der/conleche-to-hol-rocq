(** Exact composition of original lv_subst and lv_simp. The second call
    consumes the first call's actual returned level and physical memory. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplify
 AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubst AguaLLevelSubsimpCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplify
 AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubst AguaLLevelSubsimpCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubsimp.
Local Opaque invoke exec.
Theorem level_subsimp_body p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 0)value->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->
 step p(exec p fuel)levelSubsimpBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(sourceSubst name replacement value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup State Closed Input Target Replacement Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lv_subst"[Var 0;Var 1;Var 2]_ s[locals s 0;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_subst p NodeLookup AllocLookup SubstLookup fuel names levels s(locals s 0)(locals s 1)(locals s 2)value name replacement values after State Closed Input Target Replacement Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After;subst values.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lv_simp"[Var 3](Return[Var 3])(setLocs after[3%nat][child])[child]signal final eq_refl Tail)
 as[values[last[Call2 Tail2]]].
 destruct(level_simplify p NodeLookup AllocLookup CombineLookup SimplifyLookup fuel names levels(setLocs after[3%nat][child])child(sourceSubst name replacement value)values last After Read Call2)
 as[Second[handle[Values Result]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail2.
 injection Tail2 as Signal Final;subst signal final;cbn[heap].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;auto].
Qed.
Theorem level_subsimp p fuel names levels s input parameter replacement value name result returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_subst"=Some exactLevelSubst->lookup p "lv_subsimp"=Some exactLevelSubsimp->
 NameLevelState names levels(heap s)->nameScratchOpen names=false->RuntimeLevelRead levels(heap s)input value->FrontNameMeaning(heap s)parameter name->RuntimeLevelRead levels(heap s)replacement result->
 invoke p(exec p fuel)"lv_subsimp"[input;parameter;replacement]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(sourceSubst name result value)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup Lookup State Closed Input Target Replacement Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelSubsimp)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelSubsimp)with levelSubsimpBody in Body.
 destruct(level_subsimp_body p fuel names levels(AguaL.State(heap s)(localsInit[input;parameter;replacement]))value name result signal last NodeLookup AllocLookup CombineLookup SimplifyLookup SubstLookup State Closed Input Target Replacement Body)
 as[Growth[handle[Signal Read]]].
 subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.
End AguaLLevelSubsimp.
Print Assumptions AguaLLevelSubsimp.level_subsimp.
