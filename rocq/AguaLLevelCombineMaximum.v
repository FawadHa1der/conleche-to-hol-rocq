(** The original lv_comb fallback allocates precisely the source maximum
    and preserves the interpretations of both original operands. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
 AguaLRuntimeLevelConstruction AguaLLevelCombineCode.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape
 AguaLRuntimeLevelConstruction AguaLLevelCombineCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCombineMaximum.
Local Opaque invoke exec.
Theorem level_combine_maximum p fuel names levels s a b signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 1)b->
 evalC(CAnd(Compare Eq(Var 2)(Const(W 1)))(Compare Eq(Var 5)(Const(W 1))))s=Ok false->
 step p(exec p fuel)levelCombineTail s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LMax a b).
Proof.
 intros Lookup State Left Right Branch Run.
 unfold levelCombineTail in Run;cbn[step]in Run;rewrite Branch in Run;cbn[bind evalArgs evalE]in Run.
 destruct(invoke p(exec p fuel)"lh_mk"[W 2;locals s 0;locals s 1]s)as[[values after]|error]eqn:Call;
 cbn[bind]in Run;[|discriminate Run].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeMax(locals s 0)(locals s 1))(Syntax.LMax a b)).
 { exists a,b;auto. }
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeMax(locals s 0)(locals s 1))(Syntax.LMax a b)values after Lookup State Meaning Call)
 as[Locals[Growth[Stores[handle[Values Read]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Run.
 injection Run as Signal Final;subst signal final;cbn[heap];split;[exact Growth|exists handle;auto].
Qed.
End AguaLLevelCombineMaximum.
Print Assumptions AguaLLevelCombineMaximum.level_combine_maximum.
