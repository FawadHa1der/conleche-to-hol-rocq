(** The actual nested-imax distribution allocates the imax and max nodes
    from the checked operands and preserves their complete finite meanings. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn AguaLLevelDistributionCode.
Import ListNotations X64Words AguaL AguaLStage AguaLFirstCallAccepted AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction AguaLRuntimeSelectedReturn AguaLLevelDistributionCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelDistributionNested.
Local Opaque invoke exec.
Theorem level_dist1_body p fuel names levels s a b c signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)(locals s 0)a->RuntimeLevelRead levels(heap s)(locals s 1)b->RuntimeLevelRead levels(heap s)(locals s 2)c->
 step p(exec p fuel)levelDist1Body s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LMax(Syntax.LIMax a b)c).
Proof.
 intros Lookup State A B C Run.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lh_mk"[Const(W 3);Var 0;Var 1]_ s[W 3;locals s 0;locals s 1]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeIMax(locals s 0)(locals s 1))(Syntax.LIMax a b))by(exists a,b;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeIMax(locals s 0)(locals s 1))(Syntax.LIMax a b)values after Lookup State Meaning Call)
 as[Locals[First[After[child[Values Read]]]]].
 pose proof(runtime_growth_read_invariant _ _ _ _ State First _ _ C)as Retained.
 subst values;destruct after as[memory registers];cbn[locals heap]in Locals,First,After,Read,Retained,Tail;subst registers.
 destruct(runtime_call_sequence p(exec p fuel)[3%nat]"lh_mk"[Const(W 2);Var 3;Var 2](Return[Var 3])(setLocs(AguaL.State memory(locals s))[3%nat][child])[W 2;child;locals s 2]signal final eq_refl Tail)
 as[values[last[Call2 Tail2]]].
 assert(Meaning2:LevelNodeMeaning levels memory(NodeMax child(locals s 2))(Syntax.LMax(Syntax.LIMax a b)c))by(exists(Syntax.LIMax a b),c;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels(setLocs(AguaL.State memory(locals s))[3%nat][child])(NodeMax child(locals s 2))(Syntax.LMax(Syntax.LIMax a b)c)values last Lookup After Meaning2 Call2)
 as[Locals2[Second[Last[handle[Values Result]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail2.
 injection Tail2 as Signal Final;subst signal final;cbn[heap].
 split;[exact(runtime_growth_trans _ _ _ First Second)|exists handle;auto].
Qed.
Theorem level_dist1_invariant p fuel names levels s left middle right a b c returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_dist1"=Some exactLevelDist1->NameLevelInvariant names levels(heap s)->
 RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)middle b->RuntimeLevelRead levels(heap s)right c->
 invoke p(exec p fuel)"lv_dist1"[left;middle;right]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LMax(Syntax.LIMax a b)c).
Proof.
 intros AllocLookup Lookup State A B C Run.
 destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply invoke_body with(fd:=exactLevelDist1)in Run;[|exact Lookup].
 destruct Run as[signal[last[Body[Returned Final]]]].
 rewrite exec_unroll in Body;change(body exactLevelDist1)with levelDist1Body in Body.
 destruct(level_dist1_body p fuel names levels(AguaL.State(heap s)(localsInit[left;middle;right]))a b c signal last AllocLookup State A B C Body)
 as[Growth[handle[Signal Read]]].
 subst signal final;cbn[heap retVal]in Growth,Read,Returned|-*;split;[exact Growth|exists handle;auto].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_dist1 p fuel names levels s left middle right a b c returned final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->lookup p "lv_dist1"=Some exactLevelDist1->NameLevelState names levels(heap s)->
 RuntimeLevelRead levels(heap s)left a->RuntimeLevelRead levels(heap s)middle b->RuntimeLevelRead levels(heap s)right c->
 invoke p(exec p fuel)"lv_dist1"[left;middle;right]s=Ok(returned,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,returned=[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LMax(Syntax.LIMax a b)c).
Proof.
 intros Alloc Lookup State.
 exact (level_dist1_invariant p fuel names levels s left middle right a b c returned final
   Alloc Lookup (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelDistributionNested.
Print Assumptions
  AguaLLevelDistributionNested.level_dist1
  AguaLLevelDistributionNested.level_dist1_invariant.
