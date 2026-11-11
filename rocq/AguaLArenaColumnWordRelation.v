(** Full one-word store and derived-column relation through the checked
    append, real metadata write and complete optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaWordAppend
  AguaLArenaWordAppendStore AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaGrowthSource
  AguaLArenaColumnAppendFrame AguaLArenaColumnTailRelation AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix AguaLArenaColumnWordPushTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaColumns AguaLArenaAppend AguaLArenaKeyedProbe AguaLArenaWordAppend
  AguaLArenaWordAppendStore AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming AguaLArenaGrowthSource
  AguaLArenaColumnAppendFrame AguaLArenaColumnTailRelation AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix AguaLArenaColumnWordPushTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordRelation.
Definition WordColumnStore D kind schema col fallback f hashKey m on persistent scratch :=
  WordStore D kind schema hashKey m on persistent scratch /\
  ColumnRelation word (handle kind) D fallback col f m (W 0) persistent /\
  ColumnRelation word (handle kind) D fallback col f m (W 1) scratch.
Local Opaque U W add mul sub.
Theorem column_word_relation_persistent p fuel D kind schema col fallback f s r final persistent scratch d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 0 -> WordColumnStore D kind schema col fallback f fnvWord (heap s) false persistent scratch ->
  locals s 5=f dd ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
    (mapS (lvF 8) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\
  WordColumnStore D kind schema col fallback f fnvWord (heap final) false (push eqb persistent (locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width C R S Tier [Rel [PC SC]] Derived Probe Run; unfold columnWordPushBody in Run.
  destruct (column_word_push_prefix p (exec p fuel) schema col _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Column [Room Tail]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (word_append_persistent D kind schema fnvWord (heap s) persistent scratch (locals s 1) (locals s 2) d dd
    WF Width Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  assert (Layout:TierLayout schema (heap mid) (locals mid 0)).
  { eapply store_tier_layout; [rewrite T; reflexivity|exact Appended]. }
  assert (Own:ColumnRelation word (handle kind) D fallback col f (heap mid) (locals mid 0) persistent).
  { rewrite Memory,T; apply append_column_relation; assumption. }
  assert (Other:ColumnRelation word (handle kind) D fallback col f (heap mid) (W 1) scratch).
  { rewrite Memory; apply append_column_relation; assumption. }
  assert (Count:U (locals mid 3)=Z.of_nat (List.length (nodes persistent))).
  { rewrite Index; destruct Rel as [_ [_ [PR [SR G]]]]; exact (proj1 PR). }
  destruct (column_tail_relation p fuel word (handle kind) D fallback schema col f columnWordGrowCondition mid r final
    persistent (W 1) scratch eqb (locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))
    WF C R S Layout Own Other Count ltac:(rewrite Column; exact Derived) ltac:(rewrite T; discriminate) Tail)
    as [OwnFinal OtherFinal].
  rewrite T in OwnFinal.
  destruct (column_word_push_tail p fuel D kind schema col columnWordGrowCondition mid r final false (push eqb persistent (locals s 1) dd (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch
    WF Width ltac:(rewrite T; reflexivity) C R S Appended Tail) as [Result Store].
  rewrite Index in Result; split; [exact Result|].
  exact (conj Store (conj OwnFinal OtherFinal)).
Qed.
Print Assumptions column_word_relation_persistent.
Theorem column_word_relation_scratch p fuel D kind schema col fallback f s r final on persistent scratch d dd :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 1 -> WordColumnStore D kind schema col fallback f fnvWord (heap s) on persistent scratch ->
  locals s 5=f dd ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
    (mapS (lvF 8) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\
  WordColumnStore D kind schema col fallback f fnvWord (heap final) on persistent (push eqb scratch (locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width C R S Tier [Rel [PC SC]] Derived Probe Run; unfold columnWordPushBody in Run.
  destruct (column_word_push_prefix p (exec p fuel) schema col _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Column [Room Tail]]]]]]]].
  rewrite Tier in Memory,T,Index,Room.
  pose proof (word_append_scratch D kind schema fnvWord (heap s) on persistent scratch (locals s 1) (locals s 2) d dd
    WF Width Rel Probe Room) as Appended.
  rewrite <-Memory in Appended.
  assert (Layout:TierLayout schema (heap mid) (locals mid 0)).
  { eapply store_tier_layout; [rewrite T; reflexivity|exact Appended]. }
  assert (Own:ColumnRelation word (handle kind) D fallback col f (heap mid) (locals mid 0) scratch).
  { rewrite Memory,T; apply append_column_relation; assumption. }
  assert (Other:ColumnRelation word (handle kind) D fallback col f (heap mid) (W 0) persistent).
  { rewrite Memory; apply append_column_relation; assumption. }
  assert (Count:U (locals mid 3)=Z.of_nat (List.length (nodes scratch))).
  { rewrite Index; destruct Rel as [_ [_ [PR [SR G]]]]; exact (proj1 SR). }
  destruct (column_tail_relation p fuel word (handle kind) D fallback schema col f columnWordGrowCondition mid r final
    scratch (W 0) persistent eqb (locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))
    WF C R S Layout Own Other Count ltac:(rewrite Column; exact Derived) ltac:(rewrite T; discriminate) Tail)
    as [OwnFinal OtherFinal].
  rewrite T in OwnFinal.
  destruct (column_word_push_tail p fuel D kind schema col columnWordGrowCondition mid r final on persistent (push eqb scratch (locals s 1) dd (decode (makeHandle schema (W 1) (count schema (heap s) (W 1)))))
    WF Width ltac:(rewrite T; reflexivity) C R S Appended Tail) as [Result Store].
  rewrite Index in Result; split; [exact Result|].
  exact (conj Store (conj OtherFinal OwnFinal)).
Qed.
Print Assumptions column_word_relation_scratch.
End AguaLArenaColumnWordRelation.
