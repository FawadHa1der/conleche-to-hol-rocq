(** Complete original lv_subst refinement. Both actual recursive calls are
    discharged by execution-fuel induction; parameter equality is obtained
    from the persistent physical name stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstParameter AguaLLevelSubstFirst.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameGraph AguaLArenaNameLevelState AguaLArenaHandleTagTable AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstParameter AguaLLevelSubstFirst.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubst.
Local Opaque invoke exec.
Theorem level_subst_body p fuel names levels s value name replacement signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 LevelSubstContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 0)value->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->
 step p(exec p fuel)levelSubstBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(sourceSubst name replacement value).
Proof.
 intros NodeLookup Lookup Recursive State Closed Input Target Replacement Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat;4%nat;5%nat]"lv_node"[Var 0]_ s[locals s 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 0)value values after NodeLookup(state_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|parameterName];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - apply runtime_immediate_return with(values:=[locals s 0])in Tail;[|reflexivity|reflexivity].
   destruct Tail as[Signal Final];subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 0);split;[exact Signal|exact Input]].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_subst_first_successor p fuel names levels(setLocs s[3%nat;4%nat;5%nat][W 1;lhs;rhs])child name replacement signal final Lookup Recursive State Closed(proj1 Fields)Target Replacement eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_subst_first_binary p fuel names levels(setLocs s[3%nat;4%nat;5%nat][W 2;lhs;rhs])true a b name replacement signal final Lookup Recursive State Closed(proj1 Fields)(proj2 Fields)Target Replacement eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_subst_first_binary p fuel names levels(setLocs s[3%nat;4%nat;5%nat][W 3;lhs;rhs])false a b name replacement signal final Lookup Recursive State Closed(proj1 Fields)(proj2 Fields)Target Replacement eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   assert(Branch:forall result after,
    step p(exec p fuel)levelSubstParameter(setLocs s[3%nat;4%nat;5%nat][W 4;lhs;rhs])=Ok(result,after)->
    exists values,result=Returned values/\(RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(sourceSubst name replacement(Syntax.LParam parameterName)))).
   { intros result after Branch.
     destruct(level_subst_parameter p(exec p fuel)names levels(setLocs s[3%nat;4%nat;5%nat][W 4;lhs;rhs])parameterName name replacement result after State Closed Input(proj1 Fields)Target Replacement Branch)
     as[Growth[handle[Result Meaning]]].
     exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 3)(Const(W 4)))levelSubstParameter levelSubstFirst(setLocs s[3%nat;4%nat;5%nat][W 4;lhs;rhs])signal final
    (fun after values=>RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(sourceSubst name replacement(Syntax.LParam parameterName)))eq_refl Branch Tail)
   as[values[Signal[Growth[handle[Values Read]]]]].
   subst values;split;[exact Growth|exists handle;auto].
Qed.
Theorem level_subst p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_subst"=Some exactLevelSubst->
 forall fuel names levels,LevelSubstContract p fuel names levels.
Proof.
 intros NodeLookup AllocLookup Lookup;induction fuel as[|fuel IH];intros names levels s input parameter replacement value name result returned final State Closed Input Target Replacement Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactLevelSubst)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body exactLevelSubst)with levelSubstBody in Body.
   destruct(level_subst_body p fuel names levels(AguaL.State(heap s)(localsInit[input;parameter;replacement]))value name result signal last NodeLookup AllocLookup(IH names levels)State Closed Input Target Replacement Body)
   as[Growth[handle[Signal Read]]].
   subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.
End AguaLLevelSubst.
Print Assumptions AguaLLevelSubst.level_subst.
