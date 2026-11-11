(** Complete source reader plus checked insertion: the appended metadata
    is computed by the real inline hasParam program, not supplied by a caller. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaListsColumnCode AguaLArenaPairFind AguaLArenaPackKey AguaLArenaConstColumnRead AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedRelation AguaLArenaColumnPackedMap AguaLArenaPackedColumnRenaming.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaHandle AguaLArenaSchema AguaLArenaTable
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaFindRenaming
  AguaLArenaListsColumnCode AguaLArenaPairFind AguaLArenaPackKey AguaLArenaConstColumnRead AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedRelation AguaLArenaColumnPackedMap AguaLArenaPackedColumnRenaming.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaConstColumnPushBody.
Local Opaque U W add mul sub.
Theorem const_column_push_body_persistent p fuel kind schema cap col table s r final persistent scratch d :
  SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 0 -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) false persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 0) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (Seq (constColumnRead table)
    (mapS constGrowthLocal (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
      (mapS (lvF 10) (growCode (slotArray schema) ExactPair))))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 0)] /\
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) false (push pairEq persistent (locals s 1,locals s 2) (listsHasParam table (heap s) (locals s 2)) (decode (makeHandle schema (W 0) (count schema (heap s) (W 0))))) scratch.
Proof.
  intros WF Width Capacity A B C R S Tier Rel Probe Run.
  destruct (const_column_then p fuel table _ s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  destruct (mapped_column_packed_relation_persistent p fuel constGrowthLocal word kind schema cap col (W 0) (fun x=>x) mid r final
    persistent scratch d (listsHasParam table (heap s) (locals s 2)) const_growth_local_injective const_growth_local_inputs WF Width Capacity ltac:(rewrite Frame by lia; exact A) ltac:(rewrite Frame by lia; exact B) C R S
    ltac:(rewrite Frame by lia; exact Tier) ltac:(rewrite Memory; exact Rel) Value
    ltac:(rewrite Memory, (Frame 1%nat ltac:(lia)), (Frame 2%nat ltac:(lia)), (Frame 3%nat ltac:(lia)); exact Probe) Tail) as [Result Store].
  rewrite Memory in Result,Store; rewrite (Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)) in Store.
  exact (conj Result Store).
Qed.
Print Assumptions const_column_push_body_persistent.
Theorem const_column_push_body_scratch p fuel kind schema cap col table s r final on persistent scratch d :
  SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  U (locals s 1)<4294967296 -> U (locals s 2)<4294967296 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  locals s 0=W 1 -> PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap s) on persistent scratch ->
  keyedProbe (slotArray schema) (heap s) (W 1) (fnvPair (locals s 1) (locals s 2)) (packKey (locals s 1) (locals s 2))=[W 0;W 0;locals s 3;d] ->
  step p (exec p fuel) (Seq (constColumnRead table)
    (mapS constGrowthLocal (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
      (mapS (lvF 10) (growCode (slotArray schema) ExactPair))))) s=Ok (r,final) ->
  r=Returned [count schema (heap s) (W 1)] /\
  PackedColumnStore word kind schema col (W 0) (fun x=>x) fnvPair (heap final) on persistent (push pairEq scratch (locals s 1,locals s 2) (listsHasParam table (heap s) (locals s 2)) (decode (makeHandle schema (W 1) (count schema (heap s) (W 1))))).
Proof.
  intros WF Width Capacity A B C R S Tier Rel Probe Run.
  destruct (const_column_then p fuel table _ s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  destruct (mapped_column_packed_relation_scratch p fuel constGrowthLocal word kind schema cap col (W 0) (fun x=>x) mid r final
    on persistent scratch d (listsHasParam table (heap s) (locals s 2)) const_growth_local_injective const_growth_local_inputs WF Width Capacity ltac:(rewrite Frame by lia; exact A) ltac:(rewrite Frame by lia; exact B) C R S
    ltac:(rewrite Frame by lia; exact Tier) ltac:(rewrite Memory; exact Rel) Value
    ltac:(rewrite Memory, (Frame 1%nat ltac:(lia)), (Frame 2%nat ltac:(lia)), (Frame 3%nat ltac:(lia)); exact Probe) Tail) as [Result Store].
  rewrite Memory in Result,Store; rewrite (Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)) in Store.
  exact (conj Result Store).
Qed.
Print Assumptions const_column_push_body_scratch.
End AguaLArenaConstColumnPushBody.
