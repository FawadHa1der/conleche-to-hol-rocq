(** Complete actual one-word push: checked append, optional full growth,
    and returned node index, for either persistent or scratch storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaWordAppend
  AguaLArenaWordAppendStore AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaWordPushCode AguaLArenaWordPushPrefix AguaLArenaWordPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaWordAppendStore
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaWordPushCode AguaLArenaWordPushPrefix AguaLArenaWordPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushBody.
Local Opaque U W add mul sub.
Theorem word_push_body_persistent p fuel D kind schema s r final persistent scratch d dd : SchemaWF schema -> recordWidth schema=W 1 ->
  locals s 0=W 0 -> WordStore D kind schema fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (wordPushBody (recordArray schema) (slotArray schema) (countAddress schema)
    (mapS (lvF 4) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\ WordStore D kind schema fnvWord (heap final) false
    (push eqb persistent (locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width Tier Rel Probe Run; unfold wordPushBody in Run.
  destruct (word_push_prefix p (exec p fuel) schema _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Room Tail]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (word_append_persistent D kind schema fnvWord (heap s) persistent scratch (locals s 1) (locals s 2) d dd
    WF Width Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (word_push_tail p fuel D kind schema wordGrowCondition mid r final false _ scratch WF Width
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Theorem word_push_body_scratch p fuel D kind schema s r final on persistent scratch d dd : SchemaWF schema -> recordWidth schema=W 1 ->
  locals s 0=W 1 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (wordPushBody (recordArray schema) (slotArray schema) (countAddress schema)
    (mapS (lvF 4) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\ WordStore D kind schema fnvWord (heap final) on
    persistent (push eqb scratch (locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width Tier Rel Probe Run; unfold wordPushBody in Run.
  destruct (word_push_prefix p (exec p fuel) schema _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Room Tail]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (word_append_scratch D kind schema fnvWord (heap s) on persistent scratch (locals s 1) (locals s 2) d dd
    WF Width Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (word_push_tail p fuel D kind schema wordGrowCondition mid r final on persistent _ WF Width
    ltac:(rewrite T; reflexivity) Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Print Assumptions word_push_body_persistent.
Print Assumptions word_push_body_scratch.
End AguaLArenaWordPushBody.
