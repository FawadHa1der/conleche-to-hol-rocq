(** Complete original lv_dist2 uses both original operands, retaining the
    first allocated imax while allocating the second and simplifying max. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelDistributionMaximum.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn
 AguaLLevelCombineCode AguaLLevelSimplifyCode AguaLLevelDistributionCode AguaLLevelDistributionMaximum.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelDistribution.
Local Opaque invoke exec.
Theorem level_dist2_second p fuel names levels s a b c signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 2)c->RuntimeLevelRead levels(heap s)(locals s 3)(Syntax.LIMax a b)->
 step p(exec p fuel)levelDist2Second s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a b)(Syntax.LIMax a c))).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup State A C Left Run.
 destruct(runtime_call_sequence p(exec p fuel)[4%nat]"lh_mk"[Const(W 3);Var 0;Var 2]_ s[W 3;locals s 0;locals s 2]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeIMax(locals s 0)(locals s 2))(Syntax.LIMax a c))by(exists a,c;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeIMax(locals s 0)(locals s 2))(Syntax.LIMax a c)values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ Left)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct(level_dist2_maximum p fuel names levels(setLocs(AguaL.State memory(locals s))[4%nat][child])(Syntax.LIMax a b)(Syntax.LIMax a c)signal final NodeLookup AllocLookup CombineLookup SimplifyLookup After Retained Read Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_dist2_body p fuel names levels s a b c signal final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 1)b->RuntimeLevelRead levels(heap s)(locals s 2)c->
 step p(exec p fuel)levelDist2Body s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a b)(Syntax.LIMax a c))).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup State A B C Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lh_mk"[Const(W 3);Var 0;Var 1]_ s[W 3;locals s 0;locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeIMax(locals s 0)(locals s 1))(Syntax.LIMax a b))by(exists a,b;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeIMax(locals s 0)(locals s 1))(Syntax.LIMax a b)values after AllocLookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ A)as RetainedA.
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ C)as RetainedC.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,RetainedA,RetainedC,Tail;subst registers.
 destruct(level_dist2_second p fuel names levels(setLocs(AguaL.State memory(locals s))[3%nat][child])a b c signal final NodeLookup AllocLookup CombineLookup SimplifyLookup After RetainedA RetainedC Read Tail)
 as[Second Result].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exact Result].
Qed.
Theorem level_dist2_invariant p fuel names levels s left middle right a b c returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist2"=Some exactLevelDist2->
 NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)middle b->RuntimeLevelRead levels(heap s)right c->
 invoke p(exec p fuel)"lv_dist2"[left;middle;right]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a b)(Syntax.LIMax a c))).
Proof.
 intros NodeLookup AllocLookup CombineLookup SimplifyLookup Lookup State A B C Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelDist2)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelDist2)with levelDist2Body in Body.
 destruct(level_dist2_body p fuel names levels(AguaL.State(heap s)(localsInit[left;middle;right]))a b c signal last NodeLookup AllocLookup CombineLookup SimplifyLookup State A B C Body)
 as[Growth[handle[Signal Read]]].
 subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_dist2 p fuel names levels s left middle right a b c returned final:
 lookup p "lv_node"=Some(exactLevelNode arenaTagTable)->lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_comb"=Some exactLevelCombine->lookup p "lv_simp"=Some exactLevelSimplify->lookup p "lv_dist2"=Some exactLevelDist2->
 NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)middle b->RuntimeLevelRead levels(heap s)right c->
 invoke p(exec p fuel)"lv_dist2"[left;middle;right]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.Level_simplify(Syntax.LMax(Syntax.LIMax a b)(Syntax.LIMax a c))).
Proof.
 intros Node Alloc Combine Simplify Lookup State.
 exact (level_dist2_invariant p fuel names levels s left middle right a b c returned final
   Node Alloc Combine Simplify Lookup (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelDistribution.
Print Assumptions
  AguaLLevelDistribution.level_dist2
  AguaLLevelDistribution.level_dist2_invariant.
