(** Actual maximum allocation followed by the original complete simplifier. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelDistributionCode.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelSimplifyContract AguaLLevelSimplify AguaLLevelDistributionCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelDistributionMaximum.
Local Opaque invoke exec.
Theorem level_dist2_maximum p fuel names levels s a b signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 3)a->RuntimeLevelRead levels(heap s)(locals s 4)b->
 step p(exec p fuel)levelDist2Maximum s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LMax a b)).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup State A B Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lh_mk"[Const(W 2);Var 3;Var 4]_ s[W 2;locals s 3;locals s 4]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeMax(locals s 3)(locals s 4))(Syntax.LMax a b))by(exists a,b;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeMax(locals s 3)(locals s 4))(Syntax.LMax a b)values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 subst values.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lv_simp"[Var 3](Return[Var 3])(setLocs after[3%nat][child])[child]signal final eq_refl Tail)
 as[values[last[Call2 Tail2]]].
 destruct(level_simplify_invariant p NodeLookup AllocLookup CombineLookup SimplifyLookup fuel names levels(setLocs after[3%nat][child])child(Syntax.LMax a b)values last After Read Call2)
 as[Second[handle[Values Result]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail2.
 injection Tail2 as Signal Final;subst signal final;cbn[heap].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;auto].
Qed.
End AguaLLevelDistributionMaximum.
Print Assumptions AguaLLevelDistributionMaximum.level_dist2_maximum.
