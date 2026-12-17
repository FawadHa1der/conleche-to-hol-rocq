(** Ownership and physical heap updates for the cursor and local 5. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64PresizeReads X64PresizeState
  X64CheckModeFrame X64NanonFindHead X64NanonPushMemory X64NanonPushFrame
  X64RomNamesHead X64RomNameHead X64RomNameBytes X64RomBlock X64DriverRomBlock
  X64RomCopyPrepSource X64RomCommitBytes X64RomCommitSteps X64RomCommitSource
  AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLPhysicalArrayRegions
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLAbiLayout AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64Frames
  X64MemoryOwnership X64CheckAPinStart X64PresizeFrame X64PresizeReads X64PresizeState
  X64CheckModeFrame X64NanonFindHead X64NanonPushMemory X64NanonPushFrame
  X64RomNamesHead X64RomNameHead X64RomNameBytes X64RomBlock X64DriverRomBlock
  X64RomCopyPrepSource X64RomCommitBytes X64RomCommitSteps X64RomCommitSource
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalSeparation AguaLPhysicalMemoryFrame AguaLPhysicalArrayRegions
  AguaLProtectedMemory AguaLStatementPost AguaLPhysicalFrame AguaLAbiLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCommitFrame.
Local Opaque load X64.store copiedEq checkerTable.

Definition OffControl G q :=
  ~ InArray G (pos64 (layoutTable G) (AguaL.tier0 1)) (Z.to_nat (U q)).

Lemma away_control b d target base size ip pp sp input pins extra q :
  ReaderInputs b d target base size ip pp sp input pins extra -> CodeOutside base size sp q ->
  OffControl (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) q.
Proof.
  intros [Call [Size _]] Place.
  apply (proj2 (placed_outside d target base size ip pp sp input pins q Call Size Place)
    1%nat 2936 (base64 checkerTable (AguaL.tier0 1))).
  constructor; [exact (proj1 control_slot)|exact control_len|reflexivity].
Qed.

Lemma commit_word G input pins d :
  LayoutOk G -> layoutTable G = checkerTable -> FrameBounds G d 14 ->
  MemRel G (copiedEq input pins) (dmem d) ->
  (exists old, load 8 (dmem d) (cell G 1 0) = Some old) /\
  MemRel G (advancedHeap input pins) (dmem (committed G d)) /\
  (forall q, OffControl G q -> dmem (committed G d) q = dmem d q) /\
  (forall i v, (i <= 14)%nat -> NameSlot d i v -> NameSlot (committed G d) i v).
Proof.
  intros Layout Table Bounds M.
  pose proof (proj1 control_slot) as Dom. rewrite <- Table in Dom.
  assert (Fit : (0 < List.length (AguaL.words (copiedEq input pins) (AguaL.tier0 1)))%nat).
  { apply Nat2Z.inj_lt. rewrite control_room. reflexivity. }
  pose proof (cell_region G _ d 1 0 Layout M Dom Fit) as Arr.
  split; [exact (cell_owned G _ d 1 0 M Dom Fit)|].
  split; [exact (cell_memory G _ d 1 0 (W 2) Layout M Dom Fit)|]. split.
  - intros q Safe. exact (frame_memory (cell_frame G d 1 0 (W 2)) q
      (fun Hit => Safe (Arr q Hit))).
  - intros i v I Read.
    change (load 8 (dmem (heapWrite G d 1 0 (W 2))) (offset (regs d RSP) (8*i)) = Some (U v)).
    rewrite (@frame_load _ _ _ _ 8 (cell_frame G d 1 0 (W 2))); [exact Read|].
    intros j J. rewrite offset_add, <- (address_coordinate (regs d RSP)), address_offset.
    eapply array_addresses_stack_safe;
      [exact Layout|exact (proj2 (@table_pos64_bounds _ _ Dom))|exact Arr|].
    unfold FrameBounds, frameTop in Bounds. unfold InStack. lia.
Qed.

Lemma commit_local G m d :
  LayoutOk G -> FrameBounds G d 14 -> MemRel G m (dmem d) ->
  let t := pinWrite d 40 (W 0) in
  (exists old, load 8 (dmem d) (offset (regs d RSP) 40) = Some old) /\
  MemRel G m (dmem t) /\
  (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem t q = dmem d q) /\
  NameSlot t 5 (W 0) /\
  (forall i v, (i <= 14)%nat -> i <> 5%nat -> NameSlot d i v -> NameSlot t i v).
Proof.
  intros Layout Bounds M t.
  assert (Region : StackAddresses G (region (offset (regs d RSP) 40) 8)).
  { intros q [j [J Eq]]. subst q. rewrite offset_add.
    rewrite (@frame_offset_coordinate G d 14 (40+j) Layout Bounds ltac:(lia)).
    exact (@frame_byte_stack G d 14 (40+j) Bounds ltac:(lia)). }
  split.
  - apply load_owned. intros j J.
    rewrite <- (address_coordinate (offset (offset (regs d RSP) 40) j)).
    apply (mem_stack M). apply Region. exists j. split; [exact J|reflexivity].
  - split.
    + unfold t, pinWrite.
      eapply physical_memory_frame with (d:=d) (A:=region (offset (regs d RSP) 40) 8);
        [exact Layout|exact M|exact Region|apply frame_store|apply store_ownership].
    + split.
      * intros q Off. exact (pin_write_outside d 40 (W 0) q (fun Hit => Off (Region q Hit))).
      * split; [exact (name_slot_store d 5 (W 0))|].
        intros i v I Diff. exact (reader_slot_other d 5 i (W 0) v ltac:(lia) I ltac:(lia)).
Qed.
End X64RomCommitFrame.
