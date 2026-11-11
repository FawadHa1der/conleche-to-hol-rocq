(** Complete actual one-word push: checked append, optional full growth,
    and returned node index, for either persistent or scratch storage. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaWordAppend
  AguaLArenaWordAppendStore AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix AguaLArenaColumnWordPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSlots
  AguaLArenaTable AguaLArenaRelation AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaWordAppend AguaLArenaWordAppendStore
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix AguaLArenaColumnWordPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushBody.
Local Opaque U W add mul sub.
Theorem column_word_push_body_persistent p fuel D kind schema col s r final persistent scratch d dd : SchemaWF schema -> recordWidth schema=W 1 ->
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 0 -> WordStore D kind schema fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
    (mapS (lvF 8) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\ WordStore D kind schema fnvWord (heap final) false
    (push eqb persistent (locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width C R S Tier Rel Probe Run; unfold columnWordPushBody in Run.
  destruct (column_word_push_prefix p (exec p fuel) schema col _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Column [Room Tail]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (word_append_persistent D kind schema fnvWord (heap s) persistent scratch (locals s 1) (locals s 2) d dd
    WF Width Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (column_word_push_tail p fuel D kind schema col columnWordGrowCondition mid r final false _ scratch WF Width
    ltac:(rewrite T; reflexivity) C R S Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Theorem column_word_push_body_scratch p fuel D kind schema col s r final on persistent scratch d dd : SchemaWF schema -> recordWidth schema=W 1 ->
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 1 -> WordStore D kind schema fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
    (mapS (lvF 8) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\ WordStore D kind schema fnvWord (heap final) on
    persistent (push eqb scratch (locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width C R S Tier Rel Probe Run; unfold columnWordPushBody in Run.
  destruct (column_word_push_prefix p (exec p fuel) schema col _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Column [Room Tail]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (word_append_scratch D kind schema fnvWord (heap s) on persistent scratch (locals s 1) (locals s 2) d dd
    WF Width Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  destruct (column_word_push_tail p fuel D kind schema col columnWordGrowCondition mid r final on persistent _ WF Width
    ltac:(rewrite T; reflexivity) C R S Appended Tail) as [Result Store].
  rewrite Index in Result; exact (conj Result Store).
Qed.
Print Assumptions column_word_push_body_persistent.
Print Assumptions column_word_push_body_scratch.
End AguaLArenaColumnWordPushBody.
