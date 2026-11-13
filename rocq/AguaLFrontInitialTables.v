(** The actual loaded-and-presized heap has empty logical frontend ID tables.
    Length bounds come from checked capacity slots; no positive dense capacity
    is required. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLAbiInitialHeap
  AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore AguaLFrontTableRelation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLAbiInitialHeap
  AguaLCapacity AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame AguaLArenaInitialStore AguaLFrontTableRelation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInitialTables.
Theorem presized_front_table slots input pins size mode value byteArray array counter schema :
  In (CapacitySlot (tier0 array) false) slots ->
  U counter<256 -> U (memoControl schema)+2<=256 ->
  ~In (tier0 (memoArray schema)) [tier0 5;tier0 28;tier0 30] ->
  CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  FrontTableRelation array counter schema
    (presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30) (fun _=>None).
Proof.
  intros Member Counter Memo Outside [Slots [Control Rest]].
  apply front_table_zero.
  - rewrite (header_sizes (presize_tables_header_frame (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30)).
    apply Forall_forall with (x:=CapacitySlot (tier0 array) false) in Slots;[|exact Member].
    destruct Slots as [Bound _];change (Z.of_nat (length (words (setGlobal (loadHeap input pins size) mode value) (tier0 array)))<4611686018427387904) in Bound.
    lia.
  - rewrite (header_sizes (presize_tables_header_frame (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30));lia.
  - rewrite (header_sizes (presize_tables_header_frame (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30));lia.
  - intro i;apply presized_read_untouched,control_outside;discriminate.
  - intro i;apply presized_read_untouched;exact Outside.
Qed.
Theorem presized_name_level_tables slots input pins size mode value byteArray :
  In (CapacitySlot (tier0 64) false) slots -> In (CapacitySlot (tier0 65) false) slots ->
  CapacitiesN slots (setGlobal (loadHeap input pins size) mode value) ->
  let m:=presizeTablesMem (setGlobal (loadHeap input pins size) mode value) byteArray 5 28 30 in
  FrontTableRelation 64 (W 70) (MemoSchema 72 (W 64)) m (fun _=>None) /\
  FrontTableRelation 65 (W 71) (MemoSchema 73 (W 66)) m (fun _=>None).
Proof.
  intros Name Level Capacities;split;apply presized_front_table with (slots:=slots);
    try assumption;vm_compute;intuition discriminate.
Qed.
Print Assumptions presized_name_level_tables.
End AguaLFrontInitialTables.
