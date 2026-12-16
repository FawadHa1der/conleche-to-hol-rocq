(** The original first recursive operand call preserves caller registers
    and old operand meanings; the following source constructor determines
    successor allocation or the fully proved second-operand composition. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyCalls AguaLLevelSimplifyContract AguaLLevelSimplifyRight.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyCalls AguaLLevelSimplifyContract AguaLLevelSimplifyRight.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyRecurse.
Local Opaque invoke exec.
Theorem level_simplify_recurse_successor p fuel names levels s value signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->LevelSimplifyContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)value->locals s 1=W 1->
 step p(exec p fuel)levelSimplifyRecurse s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LSucc value)).
Proof.
 intros Lookup Recursive State Input Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lv_simp"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 2)value values after State Input Call)as[First[child[Values Read]]].
 pose proof(runtime_growth_shared_invariant names levels(heap s)(heap after)State First)as After.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Tail;subst registers.
 assert(Selected:evalC(Compare Eq(Var 1)(Const(W 1)))(setLocs(AguaL.State memory(locals s))[4%nat][child])=Ok true).
 { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
 assert(Branch:forall result after,
  step p(exec p fuel)levelSimplifySuccessor(setLocs(AguaL.State memory(locals s))[4%nat][child])=Ok(result,after)->
  exists values,result=Returned values/\(RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc(Syntax.Level_simplify value)))).
 { intros result after Branch.
   destruct(level_simplify_successor p fuel names levels(setLocs(AguaL.State memory(locals s))[4%nat][child])(Syntax.Level_simplify value)result after Lookup After Read Branch)
   as[Growth[handle[Result Meaning]]].
   exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
 destruct(runtime_selected_return p(exec p fuel)_ _ _ _ signal final
  (fun after values=>RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc(Syntax.Level_simplify value)))Selected Branch Tail)
 as[values[Signal[Second[handle[Values Result]]]]].
 subst values;split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;auto].
Qed.
Theorem level_simplify_recurse_binary p fuel names levels s isMax a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 LevelSimplifyContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 2)a->RuntimeLevelRead levels(heap s)(locals s 3)b->locals s 1=W(binaryTag isMax)->
 step p(exec p fuel)levelSimplifyRecurse s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(binarySource isMax a b)).
Proof.
 intros NodeLookup Lookup CombineLookup Recursive State Left Right Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lv_simp"[Var 2]_ s[locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 2)a values after State Left Call)as[First[child[Values Read]]].
 pose proof(runtime_growth_shared_invariant names levels(heap s)(heap after)State First)as After.
 pose proof(runtime_growth_read_invariant names levels(heap s)(heap after)State First _ _ Right)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 apply runtime_skip_branch in Tail.
 - destruct(level_simplify_right p fuel names levels(setLocs(AguaL.State memory(locals s))[4%nat][child])isMax a b signal final NodeLookup Lookup CombineLookup Recursive After Read Retained Tag Tail)
   as[Second Result].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
 - cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;destruct isMax;reflexivity.
Qed.
End AguaLLevelSimplifyRecurse.
Print Assumptions
  AguaLLevelSimplifyRecurse.level_simplify_recurse_binary
  AguaLLevelSimplifyRecurse.level_simplify_recurse_successor.
