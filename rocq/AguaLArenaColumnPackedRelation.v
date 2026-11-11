(** Full one-word store and derived-column relation through the checked
    append, real metadata write and complete optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
  AguaLArenaPairAppendInstances AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaGrowthSource
  AguaLArenaColumnAppendFrame AguaLArenaColumnPackedTailRelation AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushPrefix AguaLArenaColumnPackedPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaPairFind AguaLArenaPairFields AguaLArenaPairContracts AguaLArenaPackKey
  AguaLArenaPairAppendInstances AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaGrowthSource
  AguaLArenaColumnAppendFrame AguaLArenaColumnPackedTailRelation AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushPrefix AguaLArenaColumnPackedPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedRelation.
Definition PackedColumnStore D kind schema col fallback f hashKey m on persistent scratch :=
  PairStore D kind schema (packedFieldLow schema) (packedFieldHigh schema) hashKey m on persistent scratch /\
  ColumnRelation (word*word) (handle kind) D fallback col f m (W 0) persistent /\
  ColumnRelation (word*word) (handle kind) D fallback col f m (W 1) scratch.
Local Opaque U W add mul sub.
Theorem column_packed_relation_persistent p fuel D kind schema cap col fallback f s r final persistent scratch d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 0 -> PackedColumnStore D kind schema col fallback f fnvPair (heap s) false persistent scratch ->
  locals s 6=f dd ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
    (mapS (lvF 10) (growCode (slotArray schema) ExactPair))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\
  PackedColumnStore D kind schema col fallback f fnvPair (heap final) false (push pairEq persistent (locals s 1,locals s 2) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width Capacity A B C R S Tier [Rel [PC SC]] Derived Probe Run; unfold columnPackedPushBody in Run.
  destruct (column_packed_push_prefix p (exec p fuel) schema cap col _ s r final WF Width Capacity Run)
    as [mid [Memory [T [KeyA [KeyB [J [Index [Column [Room Tail]]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (packed_append_persistent D kind schema fnvPair (heap s) persistent scratch (locals s 1) (locals s 2) (locals s 3) d dd
    WF Width A B Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  assert (Layout:TierLayout schema (heap mid) (locals mid 0)).
  { eapply store_tier_layout; [rewrite T; reflexivity|exact Appended]. }
  assert (Own:ColumnRelation (word*word) (handle kind) D fallback col f (heap mid) (locals mid 0) persistent).
  { rewrite Memory,T; apply append_column_relation; assumption. }
  assert (Other:ColumnRelation (word*word) (handle kind) D fallback col f (heap mid) (W 1) scratch).
  { rewrite Memory; apply append_column_relation; assumption. }
  assert (Count:U (locals mid 4)=Z.of_nat (List.length (nodes persistent))).
  { rewrite Index; destruct Rel as [_ [_ [PR [SR G]]]]; exact (proj1 PR). }
  destruct (packed_column_tail_relation p fuel (word*word) (handle kind) D fallback schema col f columnPackedGrowCondition mid r final
    persistent (W 1) scratch pairEq (locals s 1,locals s 2) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))
    WF C R S Layout Own Other Count ltac:(rewrite Column; exact Derived) ltac:(rewrite T; discriminate) Tail)
    as [OwnFinal OtherFinal].
  rewrite T in OwnFinal.
  destruct (column_packed_push_tail p fuel D kind schema col columnPackedGrowCondition mid r final false (push pairEq persistent (locals s 1,locals s 2) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch
    WF Width ltac:(rewrite T; reflexivity) C R S Appended Tail) as [Result Store].
  rewrite Index in Result; split; [exact Result|].
  exact (conj Store (conj OwnFinal OtherFinal)).
Qed.
Print Assumptions column_packed_relation_persistent.
Theorem column_packed_relation_scratch p fuel D kind schema cap col fallback f s r final on persistent scratch d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 1 -> PackedColumnStore D kind schema col fallback f fnvPair (heap s) on persistent scratch ->
  locals s 6=f dd ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
    (mapS (lvF 10) (growCode (slotArray schema) ExactPair))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\
  PackedColumnStore D kind schema col fallback f fnvPair (heap final) on persistent (push pairEq scratch (locals s 1,locals s 2) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width Capacity A B C R S Tier [Rel [PC SC]] Derived Probe Run; unfold columnPackedPushBody in Run.
  destruct (column_packed_push_prefix p (exec p fuel) schema cap col _ s r final WF Width Capacity Run)
    as [mid [Memory [T [KeyA [KeyB [J [Index [Column [Room Tail]]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (packed_append_scratch D kind schema fnvPair (heap s) on persistent scratch (locals s 1) (locals s 2) (locals s 3) d dd
    WF Width A B Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  assert (Layout:TierLayout schema (heap mid) (locals mid 0)).
  { eapply store_tier_layout; [rewrite T; reflexivity|exact Appended]. }
  assert (Own:ColumnRelation (word*word) (handle kind) D fallback col f (heap mid) (locals mid 0) scratch).
  { rewrite Memory,T; apply append_column_relation; assumption. }
  assert (Other:ColumnRelation (word*word) (handle kind) D fallback col f (heap mid) (W 0) persistent).
  { rewrite Memory; apply append_column_relation; assumption. }
  assert (Count:U (locals mid 4)=Z.of_nat (List.length (nodes scratch))).
  { rewrite Index; destruct Rel as [_ [_ [PR [SR G]]]]; exact (proj1 SR). }
  destruct (packed_column_tail_relation p fuel (word*word) (handle kind) D fallback schema col f columnPackedGrowCondition mid r final
    scratch (W 0) persistent pairEq (locals s 1,locals s 2) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))
    WF C R S Layout Own Other Count ltac:(rewrite Column; exact Derived) ltac:(rewrite T; discriminate) Tail)
    as [OwnFinal OtherFinal].
  rewrite T in OwnFinal.
  destruct (column_packed_push_tail p fuel D kind schema col columnPackedGrowCondition mid r final on persistent (push pairEq scratch (locals s 1,locals s 2) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1)))))
    WF Width ltac:(rewrite T; reflexivity) C R S Appended Tail) as [Result Store].
  rewrite Index in Result; split; [exact Result|].
  exact (conj Store (conj OtherFinal OwnFinal)).
Qed.
Print Assumptions column_packed_relation_scratch.
End AguaLArenaColumnPackedRelation.
