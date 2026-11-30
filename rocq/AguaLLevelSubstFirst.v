(** The actual first recursive substitution retains the parameter name,
    replacement, and second source operand before the next recursive call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelSimplifyContract AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstCalls AguaLLevelSubstSecond.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameGraph AguaLArenaNameLevelState AguaLFrontNameMeaning
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeSelectedReturn
 AguaLLevelSimplifyContract AguaLLevelSubstCode AguaLLevelSubstContract AguaLLevelSubstCalls AguaLLevelSubstSecond.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubstFirst.
Local Opaque invoke exec.
Theorem level_subst_first_successor p fuel names levels s value name replacement signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->LevelSubstContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 4)value->FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->locals s 3=W 1->
 step p(exec p fuel)levelSubstFirst s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(sourceSubst name replacement(Syntax.LSucc value)).
Proof.
 intros Lookup Recursive State Closed Input Target Replacement Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_subst"[Var 4;Var 1;Var 2]_ s[locals s 4;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 4)(locals s 1)(locals s 2)value name replacement values after State Closed Input Target Replacement Call)as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Tail;subst registers.
 assert(Selected:evalC(Compare Eq(Var 3)(Const(W 1)))(setLocs(AguaL.State memory(locals s))[6%nat][child])=Ok true).
 { cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;reflexivity. }
 assert(Branch:forall result after,
  step p(exec p fuel)levelSubstSuccessor(setLocs(AguaL.State memory(locals s))[6%nat][child])=Ok(result,after)->
  exists values,result=Returned values/\(RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc(sourceSubst name replacement value)))).
 { intros result after Branch.
   destruct(level_subst_successor p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][child])(sourceSubst name replacement value)result after Lookup After Read Branch)
   as[Growth[handle[Result Meaning]]].
   exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
 destruct(runtime_selected_return p(exec p fuel)_ _ _ _ signal final
  (fun after values=>RuntimeLevelGrowth memory(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc(sourceSubst name replacement value)))Selected Branch Tail)
 as[values[Signal[Second[handle[Values Result]]]]].
 subst values;split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;auto].
Qed.
Theorem level_subst_first_binary p fuel names levels s isMax a b name replacement signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->LevelSubstContract p fuel names levels->NameLevelState names levels(heap s)->nameScratchOpen names=false->
 RuntimeLevelRead levels(heap s)(locals s 4)a->RuntimeLevelRead levels(heap s)(locals s 5)b->
 FrontNameMeaning(heap s)(locals s 1)name->RuntimeLevelRead levels(heap s)(locals s 2)replacement->locals s 3=W(binaryTag isMax)->
 step p(exec p fuel)levelSubstFirst s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(sourceSubst name replacement(binarySource isMax a b)).
Proof.
 intros Lookup Recursive State Closed Left Right Target Replacement Tag Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lv_subst"[Var 4;Var 1;Var 2]_ s[locals s 4;locals s 1;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 pose proof(@invoke_locals _ _ _ _ _ _ _ Call)as Locals.
 destruct(Recursive s(locals s 4)(locals s 1)(locals s 2)a name replacement values after State Closed Left Target Replacement Call)
 as[First[child[Values Read]]].
 pose proof(runtime_growth_shared _ _ _ _ State First)as After.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Right)as RetainedRight.
 pose proof(runtime_growth_read _ _ _ _ State First _ _ Replacement)as RetainedReplacement.
 pose proof(runtime_growth_name _ _ _ _ _ _ State First Target)as RetainedTarget.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedRight,RetainedReplacement,RetainedTarget,Tail;subst registers.
 apply runtime_skip_branch in Tail.
 - destruct(level_subst_second p fuel names levels(setLocs(AguaL.State memory(locals s))[6%nat][child])isMax a b name replacement signal final Lookup Recursive After Closed Read RetainedRight RetainedTarget RetainedReplacement Tag Tail)
   as[Second Result].
   split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
 - cbn[evalC evalCmp evalE bind setLocs setLoc locals Nat.eqb hd tl];rewrite Tag;destruct isMax;reflexivity.
Qed.
End AguaLLevelSubstFirst.
Print Assumptions AguaLLevelSubstFirst.level_subst_first_binary.
Print Assumptions AguaLLevelSubstFirst.level_subst_first_successor.
