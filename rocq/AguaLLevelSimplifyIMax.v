(** Complete original imax postprocessing, including both left shortcuts,
    the right zero/successor cases and the final checked allocation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource
 AguaLLevelSimplifyRightNode AguaLLevelSimplifyLeftSuccessor.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource
 AguaLLevelSimplifyRightNode AguaLLevelSimplifyLeftSuccessor.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyIMax.
Local Opaque invoke exec.
Theorem level_simplify_imax p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 4)a->RuntimeLevelRead levels(heap s)(locals s 5)b->
 step p(exec p fuel)levelSimplifyIMax s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(combineIMax a b).
Proof.
 intros NodeLookup Lookup CombineLookup State Left Right Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat;7%nat;8%nat]"lv_node"[Var 4]_ s[locals s 4]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 4)a values after NodeLookup(invariant_levels _ _ _ State)Left Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct a as[|child|a1 a2|a1 a2|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields.
 - destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 6)(Const(W 0)))[Var 5]_
   (setLocs s[6%nat;7%nat;8%nat][W 0;lhs;rhs])[locals s 5]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap combineIMax];split;[apply runtime_growth_refl|exists(locals s 5);split;[exact Signal|exact Right]].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   rewrite(runtime_true_branch p(exec p fuel)(Compare Eq(Var 6)(Const(W 1)))levelSimplifyLeftSuccessor levelSimplifyRightNode(setLocs s[6%nat;7%nat;8%nat][W 1;lhs;rhs])eq_refl)in Tail.
   exact(level_simplify_left_successor p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 1;lhs;rhs])child b signal final NodeLookup Lookup CombineLookup State Left Right(proj1 Fields)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 2;lhs;rhs])(Syntax.LMax a1 a2)b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 3;lhs;rhs])(Syntax.LIMax a1 a2)b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity];apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 4;lhs;rhs])(Syntax.LParam name)b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
Qed.
End AguaLLevelSimplifyIMax.
Print Assumptions AguaLLevelSimplifyIMax.level_simplify_imax.
