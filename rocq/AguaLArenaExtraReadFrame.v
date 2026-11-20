(** Other constructor reads and pool words survive the real metadata-column
    footprint, using the pinned layout's disjoint arrays and counters. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaConstructorSeparation AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool
 AguaLArenaConstructorSeparation AguaLArenaStoreReadFrame AguaLArenaExtraConstructorFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExtraReadFrame.
Local Opaque U W add.
Theorem extra_store_read_frame c d col m mf:c<>d->col<>recordArray(constructorSchema d)->col<>slotArray(constructorSchema d)->
 ExtraConstructorFrame c col m mf->StoreReadFrame(constructorSchema d)m mf.
Proof.
 intros Different ColRecord ColSlot Frame;constructor.
 - exact(extra_control_size _ _ _ _ Frame).
 - destruct(count_reserved _ (constructor_schema_wf c))as[A[B Rest]];
   apply(extra_control _ _ _ _ Frame);congruence.
 - destruct(count_reserved _ (constructor_schema_wf c))as[_[_[A B]]];
   apply(extra_control _ _ _ _ Frame);congruence.
 - intros t Tier;unfold count;apply(extra_control _ _ _ _ Frame).
   + pose proof(constructor_counters_distinct c d(W 0)t Different ltac:(change(0<2);reflexivity)Tier)as E;rewrite add_zero in E;congruence.
   + pose proof(constructor_counters_distinct c d(W 1)t Different ltac:(change(1<2);reflexivity)Tier)as E;congruence.
 - intro t;destruct(constructor_arrays_distinct c d Different)as[RR[RS[SR SS]]];split;
   apply(extra_arrays _ _ _ _ Frame);cbn[arr tierA];try congruence;
   intro E;apply(f_equal arr)in E;cbn[arr tierA tier0]in E;
   first[exact(records_ctl_distinct _ (constructor_schema_wf d)E)|exact(slots_ctl_distinct _ (constructor_schema_wf d)E)].
Qed.
Theorem extra_pool_read c col m mf:col<>0%nat->ExtraConstructorFrame c col m mf->
 forall address,poolRead mf address=poolRead m address.
Proof.
 intros Col Frame address;unfold poolRead,readWord;rewrite(extra_arrays _ _ _ _ Frame(tierA 0(poolTier address)));[reflexivity| | | |].
 - cbn[arr tierA];congruence.
 - destruct c;discriminate.
 - destruct c;discriminate.
 - intro E;apply(f_equal arr)in E;discriminate.
Qed.
End AguaLArenaExtraReadFrame.
Print Assumptions AguaLArenaExtraReadFrame.extra_store_read_frame.
