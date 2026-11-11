(** Full one-word store and derived-column relation through the checked
    append, real metadata write and complete optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
  AguaLArenaPairAppendInstances AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaGrowthSource
  AguaLArenaColumnAppendFrame AguaLArenaColumnPackedTailRelation AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushPrefix AguaLArenaColumnPackedPushTail AguaLMapState AguaLMapExec AguaLArenaColumnPackedRelation.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
  AguaLArenaPairAppendInstances AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaGrowthSource
  AguaLArenaColumnAppendFrame AguaLArenaColumnPackedTailRelation AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushPrefix AguaLArenaColumnPackedPushTail AguaLMapState AguaLMapExec AguaLArenaColumnPackedRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedMap.
Local Opaque U W add mul sub.
Theorem mapped_column_packed_relation_persistent p fuel rho D kind schema cap col fallback f s r final persistent scratch d dd :
  Injective rho -> (forall j,(j<7)%nat -> rho j=j) -> SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 0 -> PackedColumnStore D kind schema col fallback f fnvPair (heap s) false persistent scratch ->
  locals s 6=f dd ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (mapS rho (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
    (mapS (lvF 10) (growCode (slotArray schema) ExactPair)))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\
  PackedColumnStore D kind schema col fallback f fnvPair (heap final) false (push pairEq persistent (locals s 1,locals s 2) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros Inj Inputs WF Width Capacity A B C R S Tier Rel Derived Probe Run.
  assert (Locals:forall j,(j<7)%nat -> locals (pullLocals rho s) j=locals s j).
  { intros j J; change (locals s (rho j)=locals s j); rewrite Inputs by exact J; reflexivity. }
  assert (Execution:exec p (Datatypes.S fuel) (mapS rho (columnPackedPushBody (recordArray schema) (slotArray schema)
    (countAddress schema) cap col (mapS (lvF 10) (growCode (slotArray schema) ExactPair)))) s=Ok (r,final)) by exact Run.
  destruct (map_exec_success p (Datatypes.S fuel) rho _ s r final Inj Execution) as [source [Body [Memory Frame]]].
  destruct (column_packed_relation_persistent p fuel D kind schema cap col fallback f (pullLocals rho s) r source
    persistent scratch d dd WF Width Capacity ltac:(rewrite Locals by lia; exact A)
    ltac:(rewrite Locals by lia; exact B) C R S ltac:(rewrite Locals by lia; exact Tier) Rel
    ltac:(rewrite Locals by lia; exact Derived)
    ltac:(rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),(Locals 3%nat ltac:(lia)); exact Probe) Body)
    as [Result Store].
  rewrite <-Memory in Store; rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)) in Store.
  exact (conj Result Store).
Qed.
Print Assumptions mapped_column_packed_relation_persistent.
Theorem mapped_column_packed_relation_scratch p fuel rho D kind schema cap col fallback f s r final on persistent scratch d dd :
  Injective rho -> (forall j,(j<7)%nat -> rho j=j) -> SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 1 -> PackedColumnStore D kind schema col fallback f fnvPair (heap s) on persistent scratch ->
  locals s 6=f dd ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (mapS rho (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
    (mapS (lvF 10) (growCode (slotArray schema) ExactPair)))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\
  PackedColumnStore D kind schema col fallback f fnvPair (heap final) on persistent (push pairEq scratch (locals s 1,locals s 2) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros Inj Inputs WF Width Capacity A B C R S Tier Rel Derived Probe Run.
  assert (Locals:forall j,(j<7)%nat -> locals (pullLocals rho s) j=locals s j).
  { intros j J; change (locals s (rho j)=locals s j); rewrite Inputs by exact J; reflexivity. }
  assert (Execution:exec p (Datatypes.S fuel) (mapS rho (columnPackedPushBody (recordArray schema) (slotArray schema)
    (countAddress schema) cap col (mapS (lvF 10) (growCode (slotArray schema) ExactPair)))) s=Ok (r,final)) by exact Run.
  destruct (map_exec_success p (Datatypes.S fuel) rho _ s r final Inj Execution) as [source [Body [Memory Frame]]].
  destruct (column_packed_relation_scratch p fuel D kind schema cap col fallback f (pullLocals rho s) r source
    on persistent scratch d dd WF Width Capacity ltac:(rewrite Locals by lia; exact A)
    ltac:(rewrite Locals by lia; exact B) C R S ltac:(rewrite Locals by lia; exact Tier) Rel
    ltac:(rewrite Locals by lia; exact Derived)
    ltac:(rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)),(Locals 3%nat ltac:(lia)); exact Probe) Body)
    as [Result Store].
  rewrite <-Memory in Store; rewrite (Locals 1%nat ltac:(lia)),(Locals 2%nat ltac:(lia)) in Store.
  exact (conj Result Store).
Qed.
Print Assumptions mapped_column_packed_relation_scratch.
End AguaLArenaColumnPackedMap.
