(** Complete original lv_simp refinement. The finite source level and
    allocation growth are retained through both actual recursive calls;
    execution-fuel induction discharges every recursive assumption. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplifyRecurse.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplifyRecurse.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplify.
Local Opaque invoke exec.
Theorem level_simplify_body p fuel names levels s value signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 LevelSimplifyContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 0)value->
 step p(exec p fuel)levelSimplifyBody s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify value).
Proof.
 intros NodeLookup Lookup CombineLookup Recursive State Input Run.
 destruct(runtime_call_sequence p(exec p fuel)[1%nat;2%nat;3%nat]"lv_node"[Var 0]_ s[locals s 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 0)value values after NodeLookup(invariant_levels _ _ _ State)Input Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct value as[|child|a b|a b|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - destruct(runtime_immediate_return p(exec p fuel)(COr(Compare Eq(Var 1)(Const(W 0)))(Compare Eq(Var 1)(Const(W 4))))[Var 0]levelSimplifyRecurse
   (setLocs s[1%nat;2%nat;3%nat][W 0;lhs;rhs])[locals s 0]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 0);split;[exact Signal|exact Input]].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_recurse_successor p fuel names levels(setLocs s[1%nat;2%nat;3%nat][W 1;lhs;rhs])child signal final Lookup Recursive State(proj1 Fields)eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_recurse_binary p fuel names levels(setLocs s[1%nat;2%nat;3%nat][W 2;lhs;rhs])true a b signal final NodeLookup Lookup CombineLookup Recursive State(proj1 Fields)(proj2 Fields)eq_refl Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_recurse_binary p fuel names levels(setLocs s[1%nat;2%nat;3%nat][W 3;lhs;rhs])false a b signal final NodeLookup Lookup CombineLookup Recursive State(proj1 Fields)(proj2 Fields)eq_refl Tail).
 - destruct(runtime_immediate_return p(exec p fuel)(COr(Compare Eq(Var 1)(Const(W 0)))(Compare Eq(Var 1)(Const(W 4))))[Var 0]levelSimplifyRecurse
   (setLocs s[1%nat;2%nat;3%nat][W 4;lhs;rhs])[locals s 0]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 0);split;[exact Signal|exact Input]].
Qed.
Theorem level_simplify_invariant p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->
 forall fuel names levels,LevelSimplifyContract_invariant p fuel names levels.
Proof.
 intros NodeLookup AllocLookup CombineLookup Lookup;induction fuel as[|fuel IH];intros names levels s input value returned final State Input Run.
 - exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run).
 - apply invoke_body with(fd:=exactLevelSimplify)in Run;[|exact Lookup].
   destruct Run as[signal[last[Body[Returned Final]]]].
   rewrite exec_unroll in Body;change(body exactLevelSimplify)with levelSimplifyBody in Body.
   destruct(level_simplify_body p fuel names levels(AguaL.State(heap s)(localsInit[input]))value signal last NodeLookup AllocLookup CombineLookup(IH names levels)State Input Body)
   as[Growth[handle[Signal Read]]].
   subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_simplify p:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->
 forall fuel names levels,LevelSimplifyContract p fuel names levels.
Proof.
 intros Node Alloc Combine Simplify fuel names levels s input value returned final State.
 exact (level_simplify_invariant p Node Alloc Combine Simplify fuel names levels
   s input value returned final (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelSimplify.
Print Assumptions
  AguaLLevelSimplify.level_simplify
  AguaLLevelSimplify.level_simplify_invariant.
