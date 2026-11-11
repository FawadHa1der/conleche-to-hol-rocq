(** Complete actual packed-pair push: checked append, optional full growth,
    and returned node index, for either persistent or scratch storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
  AguaLArenaPairAppendInstances AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaPackedPushCode AguaLArenaPackedPushPrefix AguaLArenaPackedPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey AguaLArenaPairAppendInstances
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaPackedPushCode AguaLArenaPackedPushPrefix AguaLArenaPackedPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedPushBody.
Local Opaque U W add mul sub.
Theorem packed_push_body_persistent p fuel D kind schema cap s r final persistent scratch d dd : SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 ->
  locals s 0=W 0 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (packedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap
    (mapS (lvF 5) (growCode (slotArray schema) ExactPair))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) false
    (push pairEq persistent (locals s 1,locals s 2) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width Capacity A B Tier Rel Probe Run; unfold packedPushBody in Run.
  destruct (packed_push_prefix p (exec p fuel) schema cap _ s r final WF Width Capacity Run)
    as [mid [Memory [T [KeyA [KeyB [J [Index [Room Tail]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (packed_append_persistent D kind schema fnvPair (heap s) persistent scratch (locals s 1) (locals s 2) (locals s 3) d dd
    WF Width A B Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (packed_push_tail p fuel D kind schema packedGrowCondition mid r final false _ scratch WF Width
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Theorem packed_push_body_scratch p fuel D kind schema cap s r final on persistent scratch d dd : SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 ->
  locals s 0=W 1 -> PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (packedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap
    (mapS (lvF 5) (growCode (slotArray schema) ExactPair))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\ PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) fnvPair (heap final) on
    persistent (push pairEq scratch (locals s 1,locals s 2) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width Capacity A B Tier Rel Probe Run; unfold packedPushBody in Run.
  destruct (packed_push_prefix p (exec p fuel) schema cap _ s r final WF Width Capacity Run)
    as [mid [Memory [T [KeyA [KeyB [J [Index [Room Tail]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (packed_append_scratch D kind schema fnvPair (heap s) on persistent scratch (locals s 1) (locals s 2) (locals s 3) d dd
    WF Width A B Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (packed_push_tail p fuel D kind schema packedGrowCondition mid r final on persistent _ WF Width
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Print Assumptions packed_push_body_persistent.
Print Assumptions packed_push_body_scratch.
End AguaLArenaPackedPushBody.
