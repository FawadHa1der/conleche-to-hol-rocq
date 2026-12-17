(** The actual checker pin prefix supplies enough bytes for both
    additions. The two length reads and the base read come from the
    current heap after the indicated frame writes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64PinReads X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameTag X64RomParentFrame
  X64RomParentSteps X64RomWordSteps X64RomBlock X64RomBlockFrame
  X64RomSpanBytes X64RomSpanSteps X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaL AguaLCompilerLeaf AguaLAbiInitialHeap AguaLCheckLoadedNanonPush
  AguaLCheckLoadedPins AguaLPhysicalLayout AguaLPhysicalMemory AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Memory X64PinReads X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64RomNameTag X64RomParentFrame
  X64RomParentSteps X64RomWordSteps X64RomBlock X64RomBlockFrame
  X64RomSpanBytes X64RomSpanSteps X64NanonResumeNumeric X64ExecutionBound X64NumericExecution
  AguaLCompilerLeaf AguaLAbiInitialHeap AguaLCheckLoadedNanonPush
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomSpanRun.
Local Opaque resume X64.store load checkerTable nanonPushed AguaCheckerInlinedData0001.

Lemma pin_limit {b G input pins extra origin d} :
  LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra -> ParentFrame b G input pins origin d ->
  load 8 (dmem d) (addr d (slot R15 1488)) = Some (U (address (List.length pins))) /\
  21375 <= U (address (List.length pins)).
Proof.
  intros Layout Table Match Frame.
  destruct (reader_length G (nanonPushed input pins) d Layout Table
    (pf_memory _ _ _ _ _ _ Frame) (pf_table _ _ _ _ _ _ Frame)) as [Read Size].
  rewrite pushed_bytes in Read, Size. split; [exact Read|].
  rewrite Size, Match, List.length_app, Nat2Z.inj_add, AguaLCheckLoadedPins.pin_rom_size. lia.
Qed.

Local Lemma advance_slot_kept d i v :
  NameSlot d i v -> NameSlot (advance d) i v.
Proof. exact (fun H => H). Qed.

Local Lemma get_slot_kept d i v :
  NameSlot (putStart d) i v -> NameSlot (getSize d) i v.
Proof. exact (fun H => H). Qed.

Local Lemma end_slot_kept d limit i v :
  NameSlot d i v -> NameSlot (checkedEnd d limit) i v.
Proof. exact (fun H => H). Qed.

Local Lemma entry_slot_kept d limit base i v :
  NameSlot d i v -> NameSlot (scanEntry d limit base) i v.
Proof. exact (fun H => H). Qed.

Local Opaque NameSlot pinWrite.

Lemma kept_local d limit i v :
  (i < 6)%nat -> NameSlot d i v -> NameSlot (putEnd (putSize d) limit) i v.
Proof.
  intros I Slot.
  pose proof (reader_slot_other (advance d) 6 i (W 10) v ltac:(lia) ltac:(lia) ltac:(lia) (advance_slot_kept d i v Slot)) as Start.
  pose proof (reader_slot_other (getSize d) 7 i (W 2) v ltac:(lia) ltac:(lia) ltac:(lia)
    (get_slot_kept d i v Start)) as Size.
  exact (reader_slot_other (checkedEnd (putSize d) limit) 12 i (W 12) v
    ltac:(lia) ltac:(lia) ltac:(lia) (end_slot_kept (putSize d) limit i v Size)).
Qed.

Local Transparent NameSlot pinWrite.

Record SpanResult b G input pins origin v : Prop := {
  sr_pc : pc v = romNameOffset b 412;
  sr_frame : ParentFrame b G input pins origin (machine v);
  sr_image : BlockImage span b (dmem (machine v));
  sr_handle : NameSlot (machine v) 2 (W 0);
  sr_cursor : NameSlot (machine v) 3 (W 2);
  sr_word : NameSlot (machine v) 4 (W 2);
  sr_start : NameSlot (machine v) 6 (W 10);
  sr_size : NameSlot (machine v) 7 (W 2);
  sr_end : NameSlot (machine v) 12 (W 12);
  sr_index : regs (machine v) RAX = W 10;
  sr_next : regs (machine v) RDI = W 2;
  sr_base : regs (machine v) RCX = pinBase G;
  sr_limit : regs (machine v) RDX = address (List.length pins);
  sr_room : 21375 <= U (address (List.length pins));
  sr_source : AguaL.ld8x8 (nanonPushed input pins) (AguaL.ArrBytes pinsArray) (W 2) =
    AguaL.Ok (W 2)
}.

Lemma span_address {b G input pins origin v} :
  RomNameFits b -> SpanResult b G input pins origin v ->
  U (pc v) = b + 2436887.
Proof.
  intros Fits Result. rewrite (sr_pc _ _ _ _ _ _ Result).
  rewrite (proj2 (rom_name_addresses b Fits) 412%nat ltac:(lia)). lia.
Qed.

Local Lemma end_preserves d limit :
  ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (checkedEnd d limit).
Proof. constructor; reflexivity. Qed.

Local Lemma entry_preserves d limit base :
  ConLeche.X64PresizeGroups.X64PresizeGroups.Unchanged d (scanEntry d limit base).
Proof. constructor; reflexivity. Qed.

Theorem read_span b G input pins extra origin u :
  FrameAccess span b G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  WordResult b G input pins origin u -> BlockImage span b (dmem (machine u)) ->
  forall bits, exists v rest, drive numericExecute 26 u bits = Some (v,rest) /\
    SpanResult b G input pins origin v /\
    regs (machine v) RSP = regs (machine u) RSP /\ Preserves G (machine u) (machine v).
Proof.
  intros Write Table Match Result Image bits.
  pose proof (wb_layout _ _ _ Write) as Layout.
  pose (d := machine u). pose (limit := address (List.length pins)).
  pose (x := putStart d). pose (y := putSize d). pose (z := putEnd y limit).
  pose (a := scanEntry z limit (pinBase G)).
  pose proof (live_start (wr_frame _ _ _ _ _ _ Result) Image) as F.
  pose proof (live_same (advance d) F ltac:(constructor; reflexivity)) as A.
  destruct (live_store 6 (W 10) Write A ltac:(lia)) as [Own6 [X Start]].
  assert (Size : NameSlot x 4 (W 2)).
  { exact (reader_slot_other (advance d) 6 4 (W 10) (W 2) ltac:(lia) ltac:(lia) ltac:(lia)
      (advance_slot_kept d 4 (W 2) (wr_local _ _ _ _ _ _ Result))). }
  pose proof (live_same (getSize d) X ltac:(constructor; reflexivity)) as B.
  destruct (live_store 7 (W 2) Write B ltac:(lia)) as [Own7 [Y Count]].
  assert (Beg : NameSlot y 6 (W 10)).
  { exact (reader_slot_other (getSize d) 7 6 (W 2) (W 10) ltac:(lia) ltac:(lia) ltac:(lia) (get_slot_kept d _ _ Start)). }
  destruct (pin_limit Layout Table Match (live_parent Y)) as [Length Room].
  assert (Fit : 12 <= U limit) by (unfold limit; lia).
  pose proof (live_same (checkedEnd y limit) Y (end_preserves y limit)) as C.
  destruct (live_store 12 (W 12) Write C ltac:(lia)) as [Own12 [Z EndWord]].
  assert (Low : NameSlot z 6 (W 10)).
  { exact (reader_slot_other (checkedEnd y limit) 12 6 (W 12) (W 10)
      ltac:(lia) ltac:(lia) ltac:(lia) (end_slot_kept y limit _ _ Beg)). }
  assert (Width : NameSlot z 7 (W 2)).
  { exact (reader_slot_other (checkedEnd y limit) 12 7 (W 12) (W 2)
      ltac:(lia) ltac:(lia) ltac:(lia) (end_slot_kept y limit _ _ Count)). }
  destruct (pin_limit Layout Table Match (live_parent Z)) as [Read _].
  pose proof (reader_base_address G (nanonPushed input pins) z Table
    (pf_memory _ _ _ _ _ _ (live_parent Z)) (pf_table _ _ _ _ _ _ (live_parent Z))) as Base.
  pose proof (live_same a Z (entry_preserves z limit (pinBase G))) as Done.
  pose (Q := fun s => s = State a (romNameOffset b 412)).
  pose proof (scan_steps b z limit (pinBase G) (live_image Z) Low EndWord Read Fit Base) as Tail.
  pose proof (bound_steps b y limit 10 Q (live_image Y) Beg Count Length Fit Own12 Tail) as Middle.
  pose proof (prepare_steps b d 21 Q Image (wr_cursor _ _ _ _ _ _ Result)
    Own6 (live_image X) Size Own7 Middle) as Steps.
  assert (Run : resume 26 Q u).
  { exact (resume_at_pc _ _ _ _ (wr_pc _ _ _ _ _ _ Result) Steps). }
  destruct (runs _ _ _ Run bits) as [v [rest [Exec Eq]]].
  change (v = State a (romNameOffset b 412)) in Eq. subst v.
  exists (State a (romNameOffset b 412)),rest. split; [exact Exec|].
  split; [|exact (conj (live_sp Done) (live_keep Done))].
  constructor.
  - reflexivity.
  - exact (live_parent Done).
  - exact (live_image Done).
  - exact (entry_slot_kept z limit (pinBase G) _ _ (kept_local d limit 2 (W 0) ltac:(lia) (wr_handle _ _ _ _ _ _ Result))).
  - exact (entry_slot_kept z limit (pinBase G) _ _ (kept_local d limit 3 (W 2) ltac:(lia) (wr_cursor _ _ _ _ _ _ Result))).
  - exact (entry_slot_kept z limit (pinBase G) _ _ (kept_local d limit 4 (W 2) ltac:(lia) (wr_local _ _ _ _ _ _ Result))).
  - exact (entry_slot_kept z limit (pinBase G) _ _ Low).
  - exact (entry_slot_kept z limit (pinBase G) _ _ Width).
  - exact (entry_slot_kept z limit (pinBase G) _ _ EndWord).
  - reflexivity.
  - exact (wr_next _ _ _ _ _ _ Result).
  - reflexivity.
  - reflexivity.
  - exact Room.
  - pose proof (wr_source _ _ _ _ _ _ Result) as Source.
    now rewrite (wr_acc _ _ _ _ _ _ Result) in Source.
Qed.

End X64RomSpanRun.
