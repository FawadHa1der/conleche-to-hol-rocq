(** The reader writes its two character codes to word array zero.
    This specialisation of the nanon cell proof retains the complete
    physical memory relation. The reserved stack and installed code
    lie outside this array by the existing layout and ABI checks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64CheckModeFrame X64PresizeReads X64PresizeState X64NanonPushMemory
  X64RomNamesHead X64RomArenaReads X64DriverRomBlock
  AguaL AguaLTable AguaLTableFacts AguaLAbiLayout AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalArrayRegions AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64CheckModeFrame X64PresizeReads X64PresizeState X64NanonPushMemory
  X64RomNamesHead X64RomArenaReads X64DriverRomBlock
  AguaLTable AguaLTableFacts AguaLAbiLayout AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalArrayRegions AguaLProtectedMemory
  AguaLStatementPost AguaLPhysicalFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCopyStore.
Local Opaque checkerTable load X64.store.

Definition OffArena G q :=
  ~ InArray G (pos64 (layoutTable G) (AguaL.tier0 0)) (Z.to_nat (U q)).
Definition StoreAddress G j := offset (headerBase G 0) (8*j).
Definition put bytes G j v := X64.store 8 bytes (StoreAddress G j) (U v).

Lemma stack_off G q :
  layoutTable G = checkerTable -> LayoutOk G ->
  InStack G (Z.to_nat (U q)) -> OffArena G q.
Proof.
  intros Table Layout Stack Hit.
  apply (@layout_stack_array G Layout _ Stack).
  exists (pos64 (layoutTable G) (AguaL.tier0 0)). split; [|exact Hit].
  rewrite Table. exact (proj2 (@table_pos64_bounds _ _ (proj1 arena_slot))).
Qed.

Lemma code_off b d target base size ip pp sp input pins extra q :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  CodeOutside base size sp q ->
  OffArena (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) q.
Proof.
  intros [Call [Size _]] Safe.
  pose proof (placed_outside d target base size ip pp sp input pins q Call Size Safe) as Away.
  apply (proj2 Away 0%nat 1496 (base64 checkerTable (AguaL.tier0 0))).
  constructor; [exact (proj1 arena_slot)|exact (proj2 arena_slot)|reflexivity].
Qed.

Lemma write G m bytes j v :
  layoutTable G = checkerTable -> LayoutOk G -> MemRel G m bytes ->
  Z.of_nat j < Z.of_nat (List.length (AguaL.words m (AguaL.tier0 0))) ->
  (exists old, load 8 bytes (StoreAddress G j) = Some old) /\
  MemRel G (AguaL.set64 m (AguaL.tier0 0) (W (Z.of_nat j)) v) (put bytes G j v) /\
  (forall q, OffArena G q -> put bytes G j v q = bytes q).
Proof.
  intros Table Layout Memory Bound.
  apply Nat2Z.inj_lt in Bound.
  assert (Dom : dom64 (layoutTable G) (AguaL.tier0 0) = true).
  { rewrite Table. exact (proj1 arena_slot). }
  (* The general store rules only use the memory projection of this record. *)
  pose (d := Data (fun _ => W 0) (Flags false false false false false false)
    bytes (fun _ => ofZ 512 0)).
  split; [exact (cell_owned G m d 0 j Memory Dom Bound)|]. split.
  - exact (cell_memory G m d 0 j v Layout Memory Dom Bound).
  - intros q Safe.
    exact (frame_memory (cell_frame G d 0 j v) q
      (fun Hit => Safe (cell_region G m d 0 j Layout Memory Dom Bound q Hit))).
Qed.

Lemma save_slot G d e i v :
  layoutTable G = checkerTable -> LayoutOk G -> FrameBounds G d 14 ->
  regs e RSP = regs d RSP ->
  (forall q, OffArena G q -> dmem e q = dmem d q) ->
  (i <= 14)%nat -> NameSlot d i v -> NameSlot e i v.
Proof.
  intros Table Layout Bounds Stack Keep I Slot.
  unfold NameSlot in Slot |- *. rewrite Stack, <- Slot.
  apply load_ext. intros j J. apply Keep. apply (stack_off G _ Table Layout).
  rewrite offset_add, <- (address_coordinate (regs d RSP)), address_offset.
  rewrite bounded_coordinate.
  - unfold FrameBounds, frameTop in Bounds. unfold InStack. lia.
  - pose proof (layout_stack_end Layout).
    unfold FrameBounds, frameTop in Bounds. lia.
Qed.

End X64RomCopyStore.
