(** The three allocating tails of original lv_simp call the concrete lh_mk
    or fully proved lv_comb function and preserve all previous meanings. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombine AguaLLevelSimplifyCode.
Import ListNotations X64Words AguaL AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaHandleTagTable
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction
 AguaLRuntimeSelectedReturn AguaLLevelCombineCode AguaLLevelCombineSuccessors AguaLLevelCombine AguaLLevelSimplifyCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSimplifyCalls.
Local Opaque invoke exec.
Theorem level_simplify_successor p fuel names levels s value signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 4)value->
 step p(exec p fuel)levelSimplifySuccessor s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LSucc value).
Proof.
 intros Lookup State Read Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lh_mk"[Const(W 1);Var 4;Const(W 0)]_ s[W 1;locals s 4;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeSucc(locals s 4))(Syntax.LSucc value))by(exists value;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeSucc(locals s 4))(Syntax.LSucc value)values after Lookup State Meaning Call)
 as[Locals[Growth[Stores[handle[Values Result]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap];split;[exact Growth|exists handle;auto].
Qed.
Theorem level_simplify_imax_allocate p fuel names levels s a b signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 4)a->RuntimeLevelRead levels(heap s)(locals s 5)b->
 step p(exec p fuel)levelSimplifyAllocateIMax s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LIMax a b).
Proof.
 intros Lookup State Left Right Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lh_mk"[Const(W 3);Var 4;Var 5]_ s[W 3;locals s 4;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeIMax(locals s 4)(locals s 5))(Syntax.LIMax a b))by(exists a,b;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeIMax(locals s 4)(locals s 5))(Syntax.LIMax a b)values after Lookup State Meaning Call)
 as[Locals[Growth[Stores[handle[Values Result]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap];split;[exact Growth|exists handle;auto].
Qed.
Theorem level_simplify_combine p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 4)a->RuntimeLevelRead levels(heap s)(locals s 5)b->
 step p(exec p fuel)levelSimplifyCombine s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_combining a b).
Proof.
 intros NodeLookup Lookup CombineLookup State Left Right Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lv_comb"[Var 4;Var 5]_ s[locals s 4;locals s 5]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 destruct(level_combine_invariant p NodeLookup Lookup CombineLookup fuel names levels s(locals s 4)(locals s 5)a b values after State Left Right Call)
 as[Growth[handle[Values Result]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap];split;[exact Growth|exists handle;auto].
Qed.
End AguaLLevelSimplifyCalls.
Print Assumptions
  AguaLLevelSimplifyCalls.level_simplify_combine
  AguaLLevelSimplifyCalls.level_simplify_imax_allocate.
