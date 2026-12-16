(** Exact second-node dispatch of lv_comb: zero returns the original left
    operand; every other node reaches the source combining tail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombineTail.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombineTail.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCombineRight.
Lemma source_combining_right_zero a:Syntax.Level_combining a Syntax.LZero=a.
Proof. destruct a;reflexivity. Qed.
Local Opaque invoke exec.
Theorem level_combine_right p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->
 LevelCombineContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 1)b->
 locals s 2=W(sourceLevelTag a)->RuntimeLevelPayload levels(heap s)a(locals s 3)(locals s 4)->a<>Syntax.LZero->
 step p(exec p fuel)levelCombineRight s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Proof.
 intros NodeLookup Lookup Recursive State Left Right ATag AFields NonzeroA Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat;6%nat;7%nat]"lv_node"[Var 1]_ s[locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(runtime_level_view p fuel levels s(locals s 1)b values after NodeLookup(invariant_levels _ _ _ State)Right Call)
 as[After[lhs[rhs[Values BFields]]]].
 subst after values.
 destruct b as[|child|b1 b2|b1 b2|name];cbn[sourceLevelTag RuntimeLevelPayload]in Tail,BFields.
 - destruct(runtime_immediate_return p(exec p fuel)(Compare Eq(Var 5)(Const(W 0))) [Var 0]levelCombineTail
   (setLocs s[5%nat;6%nat;7%nat][W 0;lhs;rhs])[locals s 0]signal final eq_refl eq_refl Tail)as[Signal Final].
   subst final;cbn[heap];split;[apply runtime_growth_refl|].
   exists(locals s 0);split;[exact Signal|rewrite source_combining_right_zero;exact Left].
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_tail p fuel names levels(setLocs s[5%nat;6%nat;7%nat][W 1;lhs;rhs])a(Syntax.LSucc child)signal final Lookup Recursive State Left Right ATag eq_refl AFields BFields ltac:(exact NonzeroA)ltac:(discriminate)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_tail p fuel names levels(setLocs s[5%nat;6%nat;7%nat][W 2;lhs;rhs])a(Syntax.LMax b1 b2)signal final Lookup Recursive State Left Right ATag eq_refl AFields BFields ltac:(exact NonzeroA)ltac:(discriminate)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_tail p fuel names levels(setLocs s[5%nat;6%nat;7%nat][W 3;lhs;rhs])a(Syntax.LIMax b1 b2)signal final Lookup Recursive State Left Right ATag eq_refl AFields BFields ltac:(exact NonzeroA)ltac:(discriminate)Tail).
 - apply runtime_skip_branch in Tail;[|reflexivity].
   exact(level_combine_tail p fuel names levels(setLocs s[5%nat;6%nat;7%nat][W 4;lhs;rhs])a(Syntax.LParam name)signal final Lookup Recursive State Left Right ATag eq_refl AFields BFields ltac:(exact NonzeroA)ltac:(discriminate)Tail).
Qed.
End AguaLLevelCombineRight.
Print Assumptions AguaLLevelCombineRight.level_combine_right.
