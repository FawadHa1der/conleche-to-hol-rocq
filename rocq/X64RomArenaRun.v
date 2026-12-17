(** Extend the current frame through the three local writes. Recover
    the capacity twice, from the memory after all three writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PinReads X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomParentFrame
  X64RomBlock X64RomBlockFrame X64RomScanRun X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomArenaBytes X64RomArenaSource
  X64RomArenaReads X64RomArenaSteps AguaL AguaLAbiInitialHeap AguaLCheckLoadedNanonPush
  AguaLPhysicalLayout AguaLPhysicalMemory AguaCheckerTable.
Import X64Words X64 X64Memory X64PinReads X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomParentFrame
  X64RomBlock X64RomBlockFrame X64RomScanRun X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomArenaBytes X64RomArenaSource
  X64RomArenaReads X64RomArenaSteps AguaLAbiInitialHeap AguaLCheckLoadedNanonPush
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomArenaRun.
Local Opaque resume X64.store load checkerTable nanonPushed.


Local Lemma cursor_same d : ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (readCursor d).
Proof. constructor; reflexivity. Qed.
Local Lemma shift_same d f : ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (shifted d f).
Proof. constructor; reflexivity. Qed.
Local Lemma mask_same d g : ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (masked d g).
Proof. constructor; reflexivity. Qed.
Local Lemma tier_same d h : ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (lengthTier d h).
Proof. constructor; reflexivity. Qed.
Local Lemma offset_same d h : ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (offsetTest d h).
Proof. constructor; reflexivity. Qed.
Local Lemma size_same d j : ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (sizeTest d j).
Proof. constructor; reflexivity. Qed.

Local Lemma keep_cursor d i v :
  NameSlot d i v -> NameSlot (readCursor d) i v.
Proof. exact (reader_slot_unchanged _ _ _ _ (cursor_same d)). Qed.
Local Lemma keep_shift d f i v :
  NameSlot d i v -> NameSlot (shifted d f) i v.
Proof. exact (reader_slot_unchanged _ _ _ _ (shift_same d f)). Qed.
Local Lemma keep_mask d g i v :
  NameSlot d i v -> NameSlot (masked d g) i v.
Proof. exact (reader_slot_unchanged _ _ _ _ (mask_same d g)). Qed.
Local Lemma keep_checks d h j i v :
  NameSlot d i v -> NameSlot (sizeTest (offsetTest d h) j) i v.
Proof.
  intro Slot.
  exact (reader_slot_unchanged _ _ _ _ (size_same _ j)
    (reader_slot_unchanged _ _ _ _ (offset_same d h) Slot)).
Qed.

Local Opaque NameSlot pinWrite.

Definition arenaSpill d f g := saveIndex (saveTier (saveCursor d) f) g.
Lemma arena_keep {d i v} f g :
  NameSlot d i v -> (i <= 14)%nat -> i <> 8%nat -> i <> 10%nat -> i <> 11%nat ->
  NameSlot (arenaSpill d f g) i v.
Proof.
  intros Before Bound A B C.
  pose proof (reader_slot_other (readCursor d) 8 i (W 0) v ltac:(lia) Bound ltac:(lia)
    (keep_cursor d i v Before)) as First.
  pose proof (reader_slot_other (shifted (saveCursor d) f) 10 i (W 0) v
    ltac:(lia) Bound ltac:(lia) (keep_shift (saveCursor d) f i v First)) as Second.
  exact (reader_slot_other (masked (saveTier (saveCursor d) f) g) 11 i (W 0) v
    ltac:(lia) Bound ltac:(lia) (keep_mask (saveTier (saveCursor d) f) g i v Second)).
Qed.

Record ArenaResult b G input pins origin v : Prop := {
  ar_pc : pc v = romNameOffset b 589;
  ar_frame : ParentFrame b G input pins origin (machine v);
  ar_image : BlockImage arenaBlock b (dmem (machine v));
  ar_handle : NameSlot (machine v) 2 (W 0);
  ar_cursor : NameSlot (machine v) 3 (W 2);
  ar_word : NameSlot (machine v) 4 (W 2);
  ar_start : NameSlot (machine v) 6 (W 10);
  ar_size : NameSlot (machine v) 7 (W 2);
  ar_ptr : NameSlot (machine v) 8 (W 0);
  ar_saved : NameSlot (machine v) 9 (W 12);
  ar_tier : NameSlot (machine v) 10 (W 0);
  ar_index : NameSlot (machine v) 11 (W 0);
  ar_end : NameSlot (machine v) 12 (W 12);
  ar_available : regs (machine v) RAX = W 4294967296;
  ar_next : regs (machine v) RDI = W 2;
  ar_base : regs (machine v) RCX = pinBase G;
  ar_class : regs (machine v) RDX = W 0;
  ar_room : 21375 <= U (address (List.length pins));
  ar_word_source : AguaL.ld8x8 (nanonPushed input pins) (AguaL.ArrBytes pinsArray) (W 2) =
    AguaL.Ok (W 2);
  ar_command : ArenaCorrespondence input pins (W 0) (W 0) (W 0)
}.

Definition Finish b G input pins origin start v :=
  ArenaResult b G input pins origin v /\ regs (machine v) RSP = regs start RSP /\
  Preserves G start (machine v).

Lemma arena_guards b G input pins origin u f g :
  layoutTable G = checkerTable -> ScanResult b G input pins origin u ->
  let d := arenaSpill (machine u) f g in
  Live arenaBlock b G input pins origin (machine u) d ->
  NameSlot d 8 (W 0) -> NameSlot d 10 (W 0) -> NameSlot d 11 (W 0) ->
  resume 11 (Finish b G input pins origin (machine u)) (State d (romNameOffset b 516)).
Proof.
  intros Table Prior d F Cursor Tier Index.
  assert (Size : NameSlot d 7 (W 2)).
  { exact (arena_keep f g (sc_size _ _ _ _ _ _ Prior)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
  eapply (check_offset b d _ (live_image F) Tier Index Size).
  intro h. split.
  { exact (length_read Table (live_parent
      (live_same (lengthTier d h) F (tier_same d h))) eq_refl). }
  pose proof (live_same (offsetTest d h) F (offset_same d h)) as Middle.
  intro j. split.
  { exact (length_read Table (live_parent
      (live_same (lengthTier (offsetTest d h) j) Middle (tier_same _ j))) eq_refl). }
  pose (t := sizeTest (offsetTest d h) j).
  pose proof (live_same t Middle (size_same _ j)) as Final.
  split; [|exact (conj (live_sp Final) (live_keep Final))].
  constructor.
  - reflexivity.
  - exact (live_parent Final).
  - exact (live_image Final).
  - exact (keep_checks d h j _ _ (arena_keep f g (sc_handle _ _ _ _ _ _ Prior) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - exact (keep_checks d h j _ _ (arena_keep f g (sc_cursor _ _ _ _ _ _ Prior) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - exact (keep_checks d h j _ _ (arena_keep f g (sc_word _ _ _ _ _ _ Prior) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - exact (keep_checks d h j _ _ (arena_keep f g (sc_start _ _ _ _ _ _ Prior) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - exact (keep_checks d h j _ _ Size).
  - exact (keep_checks d h j _ _ Cursor).
  - exact (keep_checks d h j _ _ (arena_keep f g (sc_saved _ _ _ _ _ _ Prior) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - exact (keep_checks d h j _ _ Tier).
  - exact (keep_checks d h j _ _ Index).
  - exact (keep_checks d h j _ _ (arena_keep f g (sc_end _ _ _ _ _ _ Prior) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
  - reflexivity.
  - exact (sc_next _ _ _ _ _ _ Prior).
  - exact (sc_base _ _ _ _ _ _ Prior).
  - exact (sc_class _ _ _ _ _ _ Prior).
  - exact (sc_room _ _ _ _ _ _ Prior).
  - exact (sc_word_source _ _ _ _ _ _ Prior).
  - exact (generated_arena input pins).
Qed.

Theorem read_arena b G input pins origin u :
  FrameAccess arenaBlock b G -> layoutTable G = checkerTable ->
  ScanResult b G input pins origin u -> BlockImage arenaBlock b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 19 u bits = Some (v,rest) /\
    ArenaResult b G input pins origin v /\
    regs (machine v) RSP = regs (machine u) RSP /\ Preserves G (machine u) (machine v).
Proof.
  intros Access Table Prior Image bits.
  refine (runs 19 (Finish b G input pins origin (machine u)) u _ bits).
  pose (d := machine u). pose (Q := Finish b G input pins origin d).
  pose proof (sc_frame _ _ _ _ _ _ Prior) as Parent.
  pose proof (live_start Parent Image) as F.
  pose proof (cursor_read (wb_layout _ _ _ Access) Table Parent) as Read.
  pose proof (live_same (readCursor d) F (cursor_same d)) as Loaded.
  destruct (live_store 8 (W 0) Access Loaded ltac:(lia)) as [Own8 [First Slot8]].
  assert (Run : resume 19 Q (State d (romNameOffset b 470))).
  { eapply (get_cursor b d 17 Q Image Read Own8).
    eapply (get_tier b (saveCursor d) 14 Q (live_image First) Slot8).
    intro f. pose (a := saveCursor d). pose (z := saveTier a f).
    pose proof (live_same (shifted a f) First (shift_same a f)) as Shifted.
    destruct (live_store 10 (W 0) Access Shifted ltac:(lia)) as [Own10 [Second Slot10]].
    pose proof (reader_slot_other (shifted a f) 10 8 (W 0) (W 0)
      ltac:(lia) ltac:(lia) ltac:(lia) (keep_shift a f _ _ Slot8)) as Cursor.
    split; [exact Own10|].
    eapply (get_index b z 11 Q (live_image Second) Cursor).
    intro g. pose proof (live_same (masked z g) Second (mask_same z g)) as Masked.
    destruct (live_store 11 (W 0) Access Masked ltac:(lia)) as [Own11 [Third Slot11]].
    split; [exact Own11|].
    exact (arena_guards b G input pins origin u f g Table Prior Third
      (reader_slot_other (masked z g) 11 8 (W 0) (W 0) ltac:(lia) ltac:(lia) ltac:(lia) (keep_mask z g _ _ Cursor))
      (reader_slot_other (masked z g) 11 10 (W 0) (W 0) ltac:(lia) ltac:(lia) ltac:(lia) (keep_mask z g _ _ Slot10))
      Slot11). }
  exact (ConLeche.X64RomParentSteps.X64RomParentSteps.resume_at_pc _ _ _ _
    (sc_pc _ _ _ _ _ _ Prior) Run).
Qed.

End X64RomArenaRun.
