(** Complete original lv_comb refinement. Induction on actual interpreter
    fuel discharges the recursive contract; every allocation and node read
    is a call to the already proved original function. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombineRight.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombineRight.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCombine.
Local Opaque invoke exec.
Theorem level_combine_body p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 LevelCombineContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 1)b->
 step p(exec p fuel)levelCombineBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Proof.
 intros NodeLookup Lookup Recursive State Left Right Run.
 destruct(runtime_call_sequence p(exec p fuel)[2%nat;3%nat;4%nat]"lv_node"[Var 0]_ s[locals s 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 0)a values after NodeLookup(invariant_levels _ _ _ State)Left Call)
 as[After[lhs[rhs[Values AFields]]]].
 subst after values.
 destruct a as[|child|a1 a2|a1 a2|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,AFields.
 - destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 2)(Const(W 0))) [Var 1]levelCombineRight
   (setLocs s[2%nat;3%nat;4%nat][W 0;lhs;rhs])[locals s 1]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 1);split;[exact Signal|exact Right]].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_right p fuel names levels(setLocs s[2%nat;3%nat;4%nat][W 1;lhs;rhs])(Syntax.LSucc child)b signal final NodeLookup Lookup Recursive State Left Right eq_refl AFields ltac:(discriminate)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_right p fuel names levels(setLocs s[2%nat;3%nat;4%nat][W 2;lhs;rhs])(Syntax.LMax a1 a2)b signal final NodeLookup Lookup Recursive State Left Right eq_refl AFields ltac:(discriminate)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_right p fuel names levels(setLocs s[2%nat;3%nat;4%nat][W 3;lhs;rhs])(Syntax.LIMax a1 a2)b signal final NodeLookup Lookup Recursive State Left Right eq_refl AFields ltac:(discriminate)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_right p fuel names levels(setLocs s[2%nat;3%nat;4%nat][W 4;lhs;rhs])(Syntax.LParam name)b signal final NodeLookup Lookup Recursive State Left Right eq_refl AFields ltac:(discriminate)Tail).
Qed.
Theorem level_combine_invariant p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 forall fuel names levels,LevelCombineContract_invariant p fuel names levels.
Proof.
 intros NodeLookup AllocLookup Lookup;induction fuel as[|fuel IH];intros names levels s left right a b returned final State Left Right Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactLevelCombine)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body exactLevelCombine)with levelCombineBody in Body.
   destruct(level_combine_body p fuel names levels(AguaL.State(heap s)(localsInit[left;right]))a b signal last NodeLookup AllocLookup(IH names levels)State Left Right Body)
   as[Growth[handle[Signal Read]]].
   subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_combine p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 forall fuel names levels,LevelCombineContract p fuel names levels.
Proof.
 intros Node Alloc Combine fuel names levels s left right a b returned final State.
 exact (level_combine_invariant p Node Alloc Combine fuel names levels
   s left right a b returned final (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelCombine.
Print Assumptions
  AguaLLevelCombine.level_combine
  AguaLLevelCombine.level_combine_invariant.
