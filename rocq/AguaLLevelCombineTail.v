(** The original final lv_comb dispatch chooses the exact source combining
    constructor after both operands have been read by lv_node. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineMaximum AguaLLevelCombineSuccessors.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelView
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineMaximum AguaLLevelCombineSuccessors.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCombineTail.
Local Opaque invoke exec.
Theorem level_combine_tail p fuel names levels s a b signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->LevelCombineContract_invariant p fuel names levels->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 1)b->
 locals s 2=W(sourceLevelTag a)->locals s 5=W(sourceLevelTag b)->
 RuntimeLevelPayload levels(heap s)a(locals s 3)(locals s 4)->RuntimeLevelPayload levels(heap s)b(locals s 6)(locals s 7)->
 a<>Syntax.LZero->b<>Syntax.LZero->step p(exec p fuel)levelCombineTail s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Proof.
 intros Lookup Recursive State Left Right ATag BTag AFields BFields NonzeroA NonzeroB Run.
 destruct a,b;try(exfalso;apply NonzeroA;reflexivity);try(exfalso;apply NonzeroB;reflexivity).
 all:cbn[sourceLevelTag RuntimeLevelPayload]in ATag,BTag,AFields,BFields.
 all:try solve[cbn[Syntax.Level_combining];eapply level_combine_maximum;
 [exact Lookup|exact State|exact Left|exact Right|cbn[evalC evalCmp evalE bind];rewrite ATag,BTag;reflexivity|exact Run]].
 cbn[Syntax.Level_combining].
 assert(Selected:evalC(CAnd(Compare Eq(Var 2)(Const(W 1)))(Compare Eq(Var 5)(Const(W 1))))s=Ok true).
 { cbn[evalC evalCmp evalE bind];rewrite ATag,BTag;reflexivity. }
 assert(Branch:forall result after,step p(exec p fuel)levelCombineSuccessors s=Ok(result,after)->
 exists values,result=Returned values/\(RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc(Syntax.Level_combining a b)))).
 { intros result after Call.
   destruct(level_combine_successors p fuel names levels s a b result after Lookup Recursive State(proj1 AFields)(proj1 BFields)Call)
   as[Growth[handle[Result Read]]].
   exists[handle];split;[exact Result|split;[exact Growth|exists handle;auto]]. }
 destruct(runtime_selected_return p(exec p fuel)_ _ _ s signal final
 (fun after values=>RuntimeLevelGrowth(heap s)(heap after)/\exists handle,values=[handle]/\RuntimeLevelRead levels(heap after)handle(Syntax.LSucc(Syntax.Level_combining a b)))Selected Branch Run)
 as[values[Signal[Growth[handle[Values Read]]]]].
 subst values;split;[exact Growth|exists handle;auto].
Qed.
End AguaLLevelCombineTail.
Print Assumptions AguaLLevelCombineTail.level_combine_tail.
