(** Complete source reader plus checked insertion: the appended metadata
    is computed by the real inline hasParam program, not supplied by a caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead AguaLArenaColumnWordPushCode AguaLArenaColumnWordRelation.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead AguaLArenaColumnWordPushCode AguaLArenaColumnWordRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnPushBody.
Local Opaque U W add mul sub.
Theorem level_column_push_body_persistent p fuel kind schema col table s r final persistent scratch d :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 0 -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (Seq (levelColumnRead table)
    (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
      (mapS (lvF 8) (growCode (slotArray schema) ExactWord)))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) false (push eqb persistent (locals s 1) (levelHasParam table (heap s) (locals s 1)) (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width C R S Tier Rel Probe Run.
  destruct (level_column_then p (exec p fuel) table _ s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  destruct (column_word_relation_persistent p fuel word kind schema col (W 0) (fun x=>x) mid r final
    persistent scratch d (levelHasParam table (heap s) (locals s 1)) WF Width C R S
    ltac:(rewrite Frame by lia; exact Tier) ltac:(rewrite Memory; exact Rel) Value
    ltac:(rewrite Memory, (Frame 1%nat ltac:(lia)), (Frame 2%nat ltac:(lia)); exact Probe) Tail) as [Result Store].
  rewrite Memory in Result,Store; rewrite (Frame 1%nat ltac:(lia)) in Store.
  exact (conj Result Store).
Qed.
Print Assumptions level_column_push_body_persistent.
Theorem level_column_push_body_scratch p fuel kind schema col table s r final on persistent scratch d :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 1 -> WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvWord (locals s 1)) (locals s 1)=[W 0;W 0;locals s 2;d] ->
  step p (exec p fuel) (Seq (levelColumnRead table)
    (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
      (mapS (lvF 8) (growCode (slotArray schema) ExactWord)))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\
  WordColumnStore word kind schema col (W 0) (fun x=>x) fnvWord (heap final) on persistent (push eqb scratch (locals s 1) (levelHasParam table (heap s) (locals s 1)) (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width C R S Tier Rel Probe Run.
  destruct (level_column_then p (exec p fuel) table _ s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  destruct (column_word_relation_scratch p fuel word kind schema col (W 0) (fun x=>x) mid r final
    on persistent scratch d (levelHasParam table (heap s) (locals s 1)) WF Width C R S
    ltac:(rewrite Frame by lia; exact Tier) ltac:(rewrite Memory; exact Rel) Value
    ltac:(rewrite Memory, (Frame 1%nat ltac:(lia)), (Frame 2%nat ltac:(lia)); exact Probe) Tail) as [Result Store].
  rewrite Memory in Result,Store; rewrite (Frame 1%nat ltac:(lia)) in Store.
  exact (conj Result Store).
Qed.
Print Assumptions level_column_push_body_scratch.
End AguaLArenaLevelColumnPushBody.
