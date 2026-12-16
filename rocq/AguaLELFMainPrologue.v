(** Link the 17 bytes at main to the same sparse file as the checker.
    Only the 48 writable save bytes and incoming PC are required in
    the initial stack. The ELF and main never receive saved values as
    arguments. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericExecution X64ExecutionBound X64OutputExecution
  X64CallerExecution X64PLTExecution X64MainTail X64MainReturnFrame X64MainPrologue
  X64ELFMapping X64ELFCall X64ELFMainCall X64ELFContent X64ELFRelocations
  X64ELFSparse X64ELFRequestPieces AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckerImage AguaLELFCallerStack AguaLELFChecker AguaLELFWholeImage
  AguaLELFRequestImage.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericExecution X64ExecutionBound X64OutputExecution
  X64CallerExecution X64PLTExecution X64MainTail X64MainReturnFrame X64MainPrologue
  X64ELFMapping X64ELFCall X64ELFMainCall X64ELFContent X64ELFRelocations
  X64ELFSparse X64ELFRequestPieces AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckerImage AguaLELFCallerStack AguaLELFChecker AguaLELFWholeImage
  AguaLELFRequestImage.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainPrologue.

Definition away (x : X64ELFSparse.piece) :=
  (limit x <=? 1494160) || (1494177 <=? fst x).

Lemma overlay_gap xs other pos :
  forallb away xs = true -> 1494160 <= pos < 1494177 ->
  overlay xs other pos = other pos.
Proof.
  induction xs as [|[a bs] xs IH]; intros OK Range; [reflexivity|].
  cbn [forallb] in OK. apply andb_true_iff in OK as [Here Tail].
  unfold away,limit in Here. cbn [fst snd] in Here.
  rewrite orb_true_iff, !Z.leb_le in Here.
  cbn [overlay]. destruct Here.
  - rewrite put_after by lia. exact (IH Tail Range).
  - rewrite put_before by lia. exact (IH Tail Range).
Qed.

(** This computation sorts the short ELF pieces only. *)
Lemma gap_checked : forallb away (ByOffset.sort pieces) = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque checkerText pieces.
Lemma linked_prologue f :
  FileAt f 1494160 prologue -> FileAt (linked (octet f)) 1494160 prologue.
Proof.
  intros [_ [_ Read]]. split; [lia|]. split.
  - rewrite prologue_size. change (1494160 + 17 <= 2711704). lia.
  - intros i b At.
    assert (I : (i < List.length prologue)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite prologue_size in I.
    unfold linked,rebuild. rewrite (checker_outside _ _ _ checker_extent) by lia.
    rewrite (overlay_gap _ _ _ gap_checked) by lia. exact (Read i b At).
Qed.

Lemma example_slice other :
  FileAt (File 2711704 (putSlice 1494160 prologue other)) 1494160 prologue.
Proof.
  split; [lia|]. split.
  - rewrite prologue_size. change (1494160 + 17 <= 2711704). lia.
  - exact (put_hit 1494160 prologue other).
Qed.

Lemma installed_prologue f text bias value old :
  CheckerFile f text -> FileAt f 1494160 prologue ->
  0 <= bias -> 2642696 + bias < wordModulus ->
  BytesAt (install f bias value old) (mainPC bias) prologue.
Proof.
  intros FileOK [_ [_ Read]] Low High i x At.
  assert (Bound : (i < List.length prologue)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  rewrite prologue_size in Bound. rewrite (installed _ _ _ _ _ _ FileOK).
  unfold offset,mainPC. rewrite (U_W (1498256 + bias)),W_add_mod.
  rewrite (U_W (1498256 + bias + Z.of_nat i)), Z.mod_small by lia.
  rewrite relocate_outside.
  - rewrite executable_mapping by lia.
    replace (1498256 + bias + Z.of_nat i - bias - 4096) with (1494160 + Z.of_nat i) by lia.
    exact (f_equal (@Some byte) (Read _ _ At)).
  - intros slot Member. pose proof (checker_relocations slot Member). lia.
Qed.

Local Opaque stackPointer linked numericExecute pltExecute W U.
Definition atMain f value d :=
  State (mapped (linked (octet f)) 4194304 value d) (mainPC 4194304).

Definition AtSetup d target after :=
  regs after RSP = address (stackPointer+8) /\
  (forall r, r <> RSP -> regs after r = regs d r) /\
  BytesAt (dmem after) (address (stackPointer+336)) (savedWords (regs d)) /\
  Incoming stackPointer (dmem after) target.

Theorem enter_frame f value d target :
  FileAt f 1494160 prologue ->
  regs d RSP = address (stackPointer+384) ->
  Incoming stackPointer (dmem d) target -> Saves (dmem d) stackPointer ->
  forall bits, exists after,
    drive pltExecute 7 (atMain f value d) bits =
      Some (State after (setupPC 4194304),bits) /\
    AtSetup d target after /\
    Retained stackPointer (install (linked (octet f)) 4194304 value (dmem d)) (dmem after).
Proof.
  intros Slice Head Word Rooms bits.
  set (img := linked (octet f)).
  set (first := mapped img 4194304 value d).
  assert (Image : CheckerFile img checkerText).
  { destruct (linked_image (octet f)) as [[Guard _] _].
    exact (checker_slices_at _ _ Guard). }
  assert (Above : 2642696 + 4194304 <= Z.of_nat stackPointer) by (rewrite stack_address; lia).
  assert (Top : Z.of_nat (stackPointer+392) < wordModulus).
  { rewrite Nat2Z.inj_add,stack_address. unfold wordModulus. lia. }
  assert (Same : forall k, (stackPointer+336 <= k < stackPointer+392)%nat ->
      dmem first (address k) = dmem d (address k)).
  { intros k K. change (install img 4194304 value (dmem d) (address k) = dmem d (address k)).
    apply (installed_outside img checkerText 4194304 value (dmem d) _ Image).
    right. rewrite address_value by lia. lia. }
  assert (Ret : Incoming stackPointer (dmem first) target).
  { unfold Incoming in Word |- *. rewrite <- Word. apply load_ext. intros i I.
    rewrite address_offset. apply Same. lia. }
  assert (Free : Saves (dmem first) stackPointer).
  { intros k K. unfold Owned. rewrite Same by lia. exact (Rooms k K). }
  pose proof (installed_prologue img checkerText 4194304 value (dmem d)
    Image (linked_prologue f Slice) ltac:(lia) ltac:(unfold wordModulus; lia)) as Code.
  destruct (X64MainPrologue.run 4194304 stackPointer target first bits
    ltac:(lia) Above Top Head Ret Free Code) as (after & Steps & SP & Regs & Saved & Caller & Keep).
  exists after. split; [|exact (conj (conj SP (conj Regs (conj Saved Caller))) Keep)].
  exact (lift_caller _ _ _ _ (lift_output _ _ _ _ (lift_drive _ _ _ _ Steps))).
Qed.

Theorem enter f value d target :
  FileAt f 1494160 prologue ->
  regs d RSP = address (stackPointer+384) ->
  Incoming stackPointer (dmem d) target -> Saves (dmem d) stackPointer ->
  forall bits, exists after,
    drive pltExecute 7 (atMain f value d) bits =
      Some (State after (setupPC 4194304),bits) /\
    AtSetup d target after.
Proof.
  intros Slice Head Word Rooms bits.
  destruct (enter_frame f value d target Slice Head Word Rooms bits) as (after & Steps & Facts & _).
  exists after. exact (conj Steps Facts).
Qed.

End AguaLELFMainPrologue.
