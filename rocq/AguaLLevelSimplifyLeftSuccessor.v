(** The actual second left-node read recognizes precisely successor-zero;
    other successors fall through to the original right-node dispatch. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource AguaLLevelSimplifyRightNode.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLRuntimeSequenceControl AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource AguaLLevelSimplifyRightNode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyLeftSuccessor.
Local Opaque invoke exec.
Theorem level_simplify_left_successor p fuel names levels s child b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 4)(Syntax.LSucc child)->RuntimeLevelRead levels(heap s)(locals s 5)b->RuntimeLevelRead levels(heap s)(locals s 7)child->
 step p(exec p fuel)(Seq levelSimplifyLeftSuccessor levelSimplifyRightNode)s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(combineIMax(Syntax.LSucc child)b).
Proof.
 intros NodeLookup Lookup CombineLookup State Left Right Child Run.
 unfold levelSimplifyLeftSuccessor in Run;rewrite runtime_sequence_associate in Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat;7%nat;8%nat]"lv_node"[Var 7]_ s[locals s 7]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 7)child values after NodeLookup(invariant_levels _ _ _ State)Child Call)
 as[After[lhs[rhs[Values Fields]]]].
 subst after values;destruct child as[|child|a1 a2|a1 a2|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,Fields;cbn[combineIMax].
 - destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 6)(Const(W 0)))[Var 5]levelSimplifyRightNode
   (setLocs s[6%nat;7%nat;8%nat][W 0;lhs;rhs])[locals s 5]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|exists(locals s 5);split;[exact Signal|exact Right]].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 1;lhs;rhs])(Syntax.LSucc(Syntax.LSucc child))b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 2;lhs;rhs])(Syntax.LSucc(Syntax.LMax a1 a2))b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 3;lhs;rhs])(Syntax.LSucc(Syntax.LIMax a1 a2))b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_simplify_right_node p fuel names levels(setLocs s[6%nat;7%nat;8%nat][W 4;lhs;rhs])(Syntax.LSucc(Syntax.LParam name))b signal final NodeLookup Lookup CombineLookup State Left Right Tail).
Qed.
End AguaLLevelSimplifyLeftSuccessor.
Print Assumptions AguaLLevelSimplifyLeftSuccessor.level_simplify_left_successor.
