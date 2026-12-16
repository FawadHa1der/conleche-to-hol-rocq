(** Actual constructor allocation tails of lv_subst preserve the complete
    finite level interpretation and retain every original operand. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction
 AguaLRuntimeSelectedReturn AguaLLevelSubstCode.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState AguaLArenaNameLevelInvariant AguaLArenaLevelGraph AguaLArenaLevelNodeGraph
 AguaLTemporaryLevelCode AguaLRuntimeLevelMeaning AguaLRuntimeLevelGrowth AguaLRuntimeLevelShape AguaLRuntimeLevelConstruction
 AguaLRuntimeSelectedReturn AguaLLevelSubstCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelSubstCalls.
Local Opaque invoke exec.
Theorem level_subst_successor_invariant p fuel names levels s value signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 6)value->
 step p(exec p fuel)levelSubstSuccessor s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LSucc value).
Proof.
 intros Lookup State Read Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lh_mk"[Const(W 1);Var 6;Const(W 0)]_ s[W 1;locals s 6;W 0]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 assert(Meaning:LevelNodeMeaning levels(heap s)(NodeSucc(locals s 6))(Syntax.LSucc value))by(exists value;auto).
 destruct(runtime_allocate_meaning_invariant p fuel names levels s(NodeSucc(locals s 6))(Syntax.LSucc value)values after Lookup State Meaning Call)
 as[Locals[Growth[Stores[handle[Values Result]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap];split;[exact Growth|exists handle;auto].
Qed.
Theorem level_subst_allocate_node_invariant p fuel names levels s node value signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelInvariant names levels(heap s)->
 levelNodeValues node=[locals s 3;locals s 6;locals s 7]->LevelNodeMeaning levels(heap s)node value->
 step p(exec p fuel)levelSubstAllocate s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle value.
Proof.
 intros Lookup State Words Meaning Run.
 destruct(runtime_call_sequence p(exec p fuel)[6%nat]"lh_mk"[Var 3;Var 6;Var 7]_ s[locals s 3;locals s 6;locals s 7]signal final eq_refl Run)
 as[values[after[Call Tail]]].
 rewrite <-Words in Call.
 destruct(runtime_allocate_meaning_invariant p fuel names levels s node value values after Lookup State Meaning Call)
 as[Locals[Growth[Stores[handle[Values Result]]]]].
 subst values;cbn[step evalArgs evalE bind setLocs setLoc locals heap Nat.eqb hd tl]in Tail.
 injection Tail as Signal Final;subst signal final;cbn[heap];split;[exact Growth|exists handle;auto].
Qed.

(** The constructed-state interface for existing callers. *)
Theorem level_subst_allocate_node p fuel names levels s node value signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelState names levels(heap s)->
 levelNodeValues node=[locals s 3;locals s 6;locals s 7]->LevelNodeMeaning levels(heap s)node value->
 step p(exec p fuel)levelSubstAllocate s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle value.
Proof.
 intros Lookup State.
 exact (level_subst_allocate_node_invariant p fuel names levels s node value signal final
   Lookup (constructed_state_invariant _ _ _ State)).
Qed.

Theorem level_subst_successor p fuel names levels s value signal final:
 lookup p "lh_mk"=Some exactTemporaryLevelAlloc->NameLevelState names levels(heap s)->RuntimeLevelRead levels(heap s)(locals s 6)value->
 step p(exec p fuel)levelSubstSuccessor s=Ok(signal,final)->
 RuntimeLevelGrowth(heap s)(heap final)/\exists handle,signal=Returned[handle]/\RuntimeLevelRead levels(heap final)handle(Syntax.LSucc value).
Proof.
 intros Lookup State.
 exact (level_subst_successor_invariant p fuel names levels s value signal final
   Lookup (constructed_state_invariant _ _ _ State)).
Qed.
End AguaLLevelSubstCalls.
Print Assumptions
  AguaLLevelSubstCalls.level_subst_allocate_node
  AguaLLevelSubstCalls.level_subst_allocate_node_invariant
  AguaLLevelSubstCalls.level_subst_successor_invariant
  AguaLLevelSubstCalls.level_subst_successor.
