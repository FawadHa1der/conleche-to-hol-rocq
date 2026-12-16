(** The actual final imax node read selects zero, combining with a
    successor, or exact imax allocation from the source constructor. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource AguaLLevelSimplifyCalls.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource AguaLLevelSimplifyCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyRightNode.
Local Opaque invoke exec.
Theorem level_simplify_right_node p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 4)a->RuntimeLevelRead levels(heap s)(locals s 5)b->
 step p(exec p fuel)levelSimplifyRightNode s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(rightIMax a b).
Proof.
 intros NodeLookup Lookup CombineLookup State Left Right Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat;7%nat;8%nat]"lv_node"[Var 5]_ s[locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 5)b values after NodeLookup(invariant_levels _ _ _ State)Right Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct b as[|child|b1 b2|b1 b2|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields;cbn[rightIMax].
 - destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 6)(Const(W 0)))[Var 5]_
   (setLocs s[6%nat;7%nat;8%nat][W 0;lhs;rhs])[locals s 5]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 5);split;[exact Signal|exact Right]].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   assert(Branch:forall result after,
    step p(exec p fuel)levelSimplifyCombine(setLocs s[6%nat;7%nat;8%nat][W 1;lhs;rhs])=Ok(result,after)->
    exists values,result=Returned values/\(RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.Level_combining a(Syntax.LSucc child)))).
   { intros result after Branch.
     destruct(level_simplify_combine p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 1;lhs;rhs])a(Syntax.LSucc child)result after NodeLookup Lookup CombineLookup State Left Right Branch)
     as[Growth[handle[Result Read]]].
     exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
   destruct(runtime_selected_return p(exec p fuel)(Compare Eq(Var 6)(Const(W 1)))levelSimplifyCombine levelSimplifyAllocateIMax
    (setLocs s[6%nat;7%nat;8%nat][W 1;lhs;rhs])signal final
    (fun after values=>RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.Level_combining a(Syntax.LSucc child)))eq_refl Branch Tail)
   as[values[Signal[Growth[handle[Values Read]]]]].
   subst values;split;[exact Growth|exists handle;auto].
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_imax_allocate p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 2;lhs;rhs])a(Syntax.LMax b1 b2)signal final Lookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_imax_allocate p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 3;lhs;rhs])a(Syntax.LIMax b1 b2)signal final Lookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_imax_allocate p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 4;lhs;rhs])a(Syntax.LParam name)signal final Lookup State Left Right Tail).
Qed.
End AguaLLevelSimplifyRightNode.
Print Assumptions AguaLLevelSimplifyRightNode.level_simplify_right_node.
