(** Recover the exact three local words across all 180 visits and
    instantiate both caller traces, including the actual serial CALL. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64ELFMapping X64ELFMainCall
  X64OutputExecution X64OutputSteps X64OutputFrame X64CallerExecution X64CallerBytes
  X64CallerSelect X64CallerArguments X64PLTExecution X64MainAdvance X64MainLoop
  X64MainLoopChain X64MainLoopRun X64MainTest32 X64MainDec32 X64MainMapDecode
  X64MainCloseDecode X64MainClose X64MainRegionCall X64MainRegionReturn
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64ELFMapping X64ELFMainCall X64OutputExecution
  X64OutputSteps X64OutputFrame X64CallerExecution X64CallerBytes X64CallerSelect
  X64CallerArguments X64PLTExecution X64MainAdvance X64MainLoop X64MainLoopChain
  X64MainLoopRun X64MainTest32 X64MainDec32 X64MainMapDecode X64MainCloseDecode
  X64MainClose X64MainRegionCall X64MainRegionReturn AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainRegionDispatch.

Definition CallerFile f :=
  FileAt f 1494775 selectText /\ FileAt f 1494933 serialText /\
  FileAt f 1494948 mainCall /\ FileAt f 1494802 phaseAText.

Definition CallArgs b sp mode size ptr base target d :=
  regs d RDI = ptr /\ regs d RSI = size /\
  regs d RDX = site b 12400 /\ regs d RCX = W 1441908 /\
  regs d R8 = base /\ regs d R9 = W regionSize /\ regs d R13 = mode /\
  regs d RSP = address sp /\ load 8 (dmem d) (regs d RSP) = Some (U target).

Local Opaque W U load store closeExecute.

Lemma kept_local sp d final i :
  Z.of_nat (sp+48) < wordModulus -> callSP d = address sp -> Kept d final ->
  (8 <= i <= 40)%nat ->
  load 8 (dmem final) (address (sp+i)) = load 8 (dmem d) (address (sp+i)).
Proof.
  intros Top Pos (_ & _ & _ & Same) Within.
  apply load_ext. intros j J. apply Same. rewrite Pos.
  intros k K. rewrite !address_offset. intro Eq. apply (f_equal U) in Eq.
  rewrite !address_value in Eq by lia. lia.
Qed.

Lemma locals f b sp mode size ptr base d final :
  Z.of_nat (sp+48) < wordModulus -> LoopInput f b sp mode size ptr base d ->
  Kept d final ->
  Slot final 32 mode /\ Slot final 0 base /\ Slot final 8 (W regionSize) /\
  regs final R14 = size /\ regs final R15 = ptr.
Proof.
  intros Top (Input & [_ [Pos _]] & Base & Length) Keep.
  destruct Input as (Len & Ptr & SP & Jobs & _).
  pose proof (kept_local sp d final 40 Top Pos Keep ltac:(lia)) as A.
  pose proof (kept_local sp d final 8 Top Pos Keep ltac:(lia)) as B1.
  pose proof (kept_local sp d final 16 Top Pos Keep ltac:(lia)) as C.
  destruct Keep as (Stack & Size & Addr & _).
  unfold Slot in Base |- *. rewrite offset_zero, SP in Base.
  rewrite Stack, SP, offset_zero, !address_offset.
  replace (sp+8+32)%nat with (sp+40)%nat by lia.
  replace (sp+8+8)%nat with (sp+16)%nat by lia.
  rewrite A, B1, C. exact (conj Jobs (conj Base (conj Length
    (conj (eq_trans Size Len) (eq_trans Addr Ptr))))).
Qed.

Lemma call_args b sp mode size ptr base d next target :
  regs d R14 = size -> regs d R15 = ptr -> callSP d = address sp ->
  CallerArgs b d mode base (W regionSize) next ->
  CallArgs b sp mode size ptr base target (callState next target) /\
  dmem (callState next target) = store 8 (dmem d) (address sp) (U target).
Proof.
  intros Len Ptr Pos [A N P K R L M S Mem].
  assert (Stack : callSP next = address sp) by (unfold callSP; rewrite S; exact Pos).
  split.
  - split; [rewrite call_register by discriminate; exact (eq_trans A Ptr)|].
    split; [rewrite call_register by discriminate; exact (eq_trans N Len)|].
    split; [rewrite call_register by discriminate; exact P|].
    split; [rewrite call_register by discriminate; exact K|].
    split; [rewrite call_register by discriminate; exact R|].
    split; [rewrite call_register by discriminate; exact L|].
    split; [rewrite call_register by discriminate; exact M|].
    split; [rewrite call_stack; exact Stack|].
    exact (@call_return_word next target).
  - change (store 8 (dmem next) (callSP next) (U target) = store 8 (dmem d) (address sp) (U target)).
    rewrite Mem, Stack. reflexivity.
Qed.

Lemma caller_lift n s bits result :
  drive callerExecute n s bits = Some result -> drive closeExecute n s bits = Some result.
Proof. intro Run. apply lift_map, lift_argv, lift_test, lift_loop, lift_plt, lift_caller. exact Run. Qed.

Theorem dispatch f b sp mode size ptr base d final bits :
  Z.of_nat (sp+48) < wordModulus -> CallerFile f ->
  LoopInput f b sp mode size ptr base d -> Live f b sp final -> Kept d final ->
  (jobs mode < 2 ->
    exists out, drive closeExecute 10 (State final (site b 1498871)) bits =
      Some (State out (startPC b),bits) /\
      CallArgs b sp mode size ptr base (returnPC b) out /\
      dmem out = store 8 (dmem final) (address sp) (U (returnPC b))) /\
  (2 <= jobs mode ->
    exists out, drive closeExecute 12 (State final (site b 1498871)) bits =
      Some (State out (site b 1500476),bits) /\
      CallArgs b sp mode size ptr base (site b 1498924) out /\
      dmem out = store 8 (dmem final) (address sp) (U (site b 1498924))).
Proof.
  intros Top (Select & Serial & Code & Phase) Input (Image & SP & Free) Keep.
  destruct (locals f b sp mode size ptr base d final Top Input Keep)
    as (Mode & Region & Length & Len & Ptr).
  pose proof (select_loaded f b _ Image Select) as Start.
  split.
  - intro Few.
    pose proof (to_serial b final mode base (W regionSize) bits Start
      (serial_loaded f b _ Image Serial) Mode Region Length Few) as SerialRun.
    cbn zeta in SerialRun. destruct SerialRun as [Trace Args].
    set (next := beforeSerial b final mode base (W regionSize)).
    assert (Call : BytesAt (dmem final) (callPC b) mainCall).
    { refine (to_bytes f b _ 1499044 1494948 mainCall Image Code _).
      intros i Bound. change (i < 5)%nat in Bound. unfold Offsets. lia. }
    pose proof (X64ELFMainCall.call_step b next bits Call Free) as Actual.
    assert (Last : drive closeExecute 1 (State next (callPC b)) bits =
      Some (State (callState next (returnPC b)) (startPC b),bits)).
    { apply caller_lift, lift_output, X64OutputExecution.lift_drive.
      cbn [drive]. rewrite Actual. reflexivity. }
    exists (callState next (returnPC b)). split.
    + exact (X64MainMoves.drive_more closeExecute 9 1 _ _ _ _ _ _
        (caller_lift _ _ _ _ Trace) Last).
    + exact (call_args b sp mode size ptr base final next (returnPC b) Len Ptr SP Args).
  - intro Many.
    pose proof (to_phase_a b final mode base (W regionSize) bits Start
      (phase_a_loaded f b _ Image Phase) Mode Region Length Many Free) as PhaseRun.
    cbn zeta in PhaseRun. destruct PhaseRun as (Trace & Args & _).
    set (next := beforePhaseA b final mode base (W regionSize)).
    exists (callState next (site b 1498924)). split.
    + exact (caller_lift _ _ _ _ Trace).
    + exact (call_args b sp mode size ptr base final next (site b 1498924) Len Ptr SP Args).
Qed.

End X64MainRegionDispatch.
Print Assumptions X64MainRegionDispatch.locals X64MainRegionDispatch.dispatch.
