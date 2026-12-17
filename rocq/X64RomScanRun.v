(** Continue the same physical parent frame. The MOVZX instructions
    and both class tests use the same data heap. Only slot 9 is written. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PinReads X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomParentFrame
  X64RomBlock X64RomBlockFrame X64RomSpanRun X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomScanBytes X64RomScanSource X64RomScanReads
  X64RomScanSteps AguaL AguaLAbiInitialHeap AguaLCheckLoadedNanonPush
  AguaLPhysicalLayout AguaLPhysicalMemory AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Memory X64PinReads X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomParentFrame
  X64RomBlock X64RomBlockFrame X64RomSpanRun X64NanonResumeNumeric
  X64ExecutionBound X64NumericExecution X64RomScanBytes X64RomScanSource X64RomScanReads
  X64RomScanSteps AguaLAbiInitialHeap AguaLCheckLoadedNanonPush
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomScanRun.
Local Opaque resume X64.store load checkerTable nanonPushed AguaCheckerInlinedData0001.

Local Lemma scanned_slot d i v :
  NameSlot d i v -> NameSlot (afterEq d) i v.
Proof. exact (fun H => H). Qed.

Local Lemma result_slot d i v :
  NameSlot (scanSpill d) i v -> NameSlot (scanCheck d) i v.
Proof. exact (fun H => H). Qed.

Lemma scan_keep {d i v} :
  NameSlot d i v -> (i <= 14)%nat -> i <> 9%nat ->
  NameSlot (scanSpill (afterEq d)) i v.
Proof.
  intros Before Bound Diff. exact (reader_slot_other (afterEq d) 9 i (W 12) v
    ltac:(lia) Bound ltac:(lia) (scanned_slot d i v Before)).
Qed.

Record ScanResult b G input pins origin v : Prop := {
  sc_pc : pc v = romNameOffset b 470;
  sc_frame : ParentFrame b G input pins origin (machine v);
  sc_image : BlockImage scanBlock b (dmem (machine v));
  sc_handle : NameSlot (machine v) 2 (W 0);
  sc_cursor : NameSlot (machine v) 3 (W 2);
  sc_word : NameSlot (machine v) 4 (W 2);
  sc_start : NameSlot (machine v) 6 (W 10);
  sc_size : NameSlot (machine v) 7 (W 2);
  sc_saved : NameSlot (machine v) 9 (W 12);
  sc_end : NameSlot (machine v) 12 (W 12);
  sc_index : regs (machine v) RAX = W 12;
  sc_next : regs (machine v) RDI = W 2;
  sc_base : regs (machine v) RCX = pinBase G;
  sc_class : regs (machine v) RDX = W 0;
  sc_room : 21375 <= U (address (List.length pins));
  sc_word_source : AguaL.ld8x8 (nanonPushed input pins) (AguaL.ArrBytes pinsArray) (W 2) =
    AguaL.Ok (W 2);
  sc_command : ScanCorrespondence input pins (regs (machine v) RAX)
}.

Local Lemma first_preserves d :
  ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (afterE d).
Proof. constructor; reflexivity. Qed.

Local Lemma second_preserves d :
  ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged (afterE d) (afterEq d).
Proof. constructor; reflexivity. Qed.

Local Lemma result_preserves d :
  ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged (scanSpill d) (scanCheck d).
Proof. constructor; reflexivity. Qed.

Theorem read_scan b G input pins extra origin u :
  FrameAccess scanBlock b G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  SpanResult b G input pins origin u -> BlockImage scanBlock b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 18 u bits = Some (v,rest) /\
    ScanResult b G input pins origin v /\
    regs (machine v) RSP = regs (machine u) RSP /\ Preserves G (machine u) (machine v).
Proof.
  intros Access Table Match Result Image bits.
  pose (d := machine u). pose (a := afterE d). pose (z := afterEq d).
  pose (t := scanCheck z).
  pose proof (sr_index _ _ _ _ _ _ Result) as Index.
  pose proof (sr_base _ _ _ _ _ _ Result) as Base.
  pose proof (sr_end _ _ _ _ _ _ Result) as EndWord.
  pose proof (live_start (sr_frame _ _ _ _ _ _ Result) Image) as F.
  destruct (pin_chars input pins extra Match) as [E q].
  pose proof (char_reads (W 10) (B 69) Table (live_parent F) Base Index E class_E) as First.
  pose proof (live_same a F (first_preserves d)) as Mid.
  assert (Index11 : regs a RAX = W 11) by exact (@char_index d (B 69) _ Index).
  pose proof (char_reads (W 11) (B 113) Table (live_parent Mid) Base Index11 q class_q) as Second.
  assert (Index12 : regs z RAX = W 12) by exact (@char_index a (B 113) _ Index11).
  pose proof (live_same z Mid (second_preserves d)) as Seen.
  destruct (live_store 9 (W 12) Access Seen ltac:(lia)) as [Owned [Saved Value]].
  pose proof (scan_keep EndWord ltac:(lia) ltac:(lia)) as Limit.
  pose proof (scan_spill b z Image Index12 Owned (live_image Saved) Value Limit) as Tail.
  pose (Q := fun s => s = State t (romNameOffset b 470)).
  pose proof (two_chars b d 4 Q Image Index EndWord First Second Tail) as Steps.
  assert (Run : resume 18 Q u).
  { exact (ConLeche.X64RomParentSteps.X64RomParentSteps.resume_at_pc _ _ _ _ (sr_pc _ _ _ _ _ _ Result) Steps). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Eq]]].
  change (v = State t (romNameOffset b 470)) in Eq. subst v.
  exists (State t (romNameOffset b 470)),rest. split; [exact Exec|].
  pose proof (live_same t Saved (result_preserves z)) as Final.
  split; [|exact (conj (live_sp Final) (live_keep Final))].
  constructor.
  - reflexivity.
  - exact (live_parent Final).
  - exact (live_image Final).
  - exact (result_slot z _ _ (scan_keep (sr_handle _ _ _ _ _ _ Result) ltac:(lia) ltac:(lia))).
  - exact (result_slot z _ _ (scan_keep (sr_cursor _ _ _ _ _ _ Result) ltac:(lia) ltac:(lia))).
  - exact (result_slot z _ _ (scan_keep (sr_word _ _ _ _ _ _ Result) ltac:(lia) ltac:(lia))).
  - exact (result_slot z _ _ (scan_keep (sr_start _ _ _ _ _ _ Result) ltac:(lia) ltac:(lia))).
  - exact (result_slot z _ _ (scan_keep (sr_size _ _ _ _ _ _ Result) ltac:(lia) ltac:(lia))).
  - exact (result_slot z _ _ Value).
  - exact (result_slot z _ _ Limit).
  - reflexivity.
  - exact (sr_next _ _ _ _ _ _ Result).
  - exact Base.
  - reflexivity.
  - exact (sr_room _ _ _ _ _ _ Result).
  - exact (sr_source _ _ _ _ _ _ Result).
  - exact (generated_scan input pins extra Match).
Qed.

End X64RomScanRun.
