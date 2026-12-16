(** The actual second recursive simplification retains the first operand's
    meaning across its writes, then calls the proved max or imax tail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource AguaLLevelSimplifyCalls AguaLLevelSimplifyIMax AguaLLevelSimplifyContract.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifySource AguaLLevelSimplifyCalls AguaLLevelSimplifyIMax AguaLLevelSimplifyContract.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyRight.
Local Opaque invoke exec.
Theorem level_simplify_right p fuel names levels s isMax a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 LevelSimplifyContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 4)(Syntax.Level_simplify a)->RuntimeLevelRead levels(heap s)(locals s 3)b->locals s 1=W(binaryTag isMax)->
 step p(exec p fuel)levelSimplifyRight s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(binarySource isMax a b)).
Proof.
 intros NodeLookup Lookup CombineLookup Recursive State Left Right Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[5%nat]"lv_simp"[Var 3]_ s[locals s 3]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 3)b values after State Right Call)as[First[child[Values Read]]].
 pose proof(runtime_growth_shared_invariant names levels(heap s)(heap after)State First)as After.
 pose proof(runtime_growth_read_invariant names levels(heap s)(heap after)State First _ _ Left)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct isMax;cbn[binaryTag]in Tag;cbn[binarySource].
 - assert(Selected:evalC(Compare Eq(Var 1)(Const(W 2)))(setLocs(AguaL.State memory(locals s))[5%nat][child])=Ok true).
   { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
   assert(Branch:forall result after,
    step p(exec p fuel)levelSimplifyCombine(setLocs(AguaL.State memory(locals s))[5%nat][child])=Ok(result,after)->
    exists values,result=Returned values/\(RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.Level_combining(Syntax.Level_simplify a)(Syntax.Level_simplify b)))).
   { intros result after Branch.
     destruct(level_simplify_combine p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])(Syntax.Level_simplify a)(Syntax.Level_simplify b)result after NodeLookup Lookup CombineLookup After Retained Read Branch)
     as[Growth[handle[Result Meaning]]].
     exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
   destruct(runtime_selected_return p(exec p fuel)_ _ _ _ signal final
    (fun after values=>RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.Level_combining(Syntax.Level_simplify a)(Syntax.Level_simplify b)))Selected Branch Tail)
   as[values[Signal[Second[handle[Values Result]]]]].
   subst values;split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;auto].
 - apply runtime_skip_branch in Tail.
   + destruct(level_simplify_imax p fuel names levels(setLocs(AguaL.State memory(locals s))[5%nat][child])(Syntax.Level_simplify a)(Syntax.Level_simplify b)signal final NodeLookup Lookup CombineLookup After Retained Read Tail)
     as[Second[handle[Signal Result]]].
     split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;split;[exact Signal|rewrite source_simplify_imax;exact Result]].
   + cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity.
Qed.
End AguaLLevelSimplifyRight.
Print Assumptions AguaLLevelSimplifyRight.level_simplify_right.
