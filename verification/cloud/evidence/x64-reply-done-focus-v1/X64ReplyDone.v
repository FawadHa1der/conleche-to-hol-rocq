(** First-phase decline and low-value returns use the same eight
    instructions. PUSH writes the external address before the RET
    fetch. The overwritten stack word is outside code in both routes. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64CallHoare X64ExecutionBound
  X64NumericExecution X64CodeOverlay X64AbiOverlay X64InternalImage
  X64DriverEntryBytes X64CheckerSetup X64ReservedRows X64ReplyRows
  X64ReplyFinish X64ReplyRoute
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMemoryFrame
  AguaLCompilerLeaf AguaLCompilerOutcome AguaLTrampolineExit
  AguaLAbiLayout AguaLDriverSavedWords AguaLDriverRestore AguaLDriverFinish
  AguaLDriverFinishOutcome
  AguaLProtectedFinish AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64Frames X64CallHoare X64ExecutionBound
  X64NumericExecution X64CodeOverlay X64AbiOverlay X64InternalImage
  X64DriverEntryBytes X64CheckerSetup X64ReservedRows X64ReplyRows
  X64ReplyFinish X64ReplyRoute
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLExternalMemoryFrame
  AguaLCompilerLeaf AguaLCompilerOutcome AguaLTrampolineExit
  AguaLAbiLayout AguaLDriverSavedWords AguaLDriverRestore AguaLDriverFinish
  AguaLDriverFinishOutcome.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyDone.
Local Opaque drive numericExecute checkerTable checkerImage abiNeed Nat.pow.

Definition returnedDriver d target save :=
  driverFinished d (W X64DriverEntryBytes.allocation) target save.

Lemma stack_word_image b m sp base size ip ni pp np v :
  AbiImageApart (checkerImage b) base size ip ni pp np sp ->
  LoadedImage (checkerImage b) m ->
  LoadedImage (checkerImage b) (store 8 m (address sp) (U v)).
Proof.
  intros Apart Image q x Cell. rewrite store_word_frame; [exact (Image q x Cell)|].
  intros i I Eq. subst q. rewrite address_offset in Cell.
  assert (Here : AbiAddress base size ip ni pp np sp (sp+i)).
  { left. right. lia. }
  rewrite (Apart _ Here) in Cell. discriminate.
Qed.

Lemma done_slice b d target save old :
  Slice (routeStart b) routeOctets (dmem d) ->
  Slice (routeStart b) routeOctets (store 8 (dmem d) (callSP d) (U target)) ->
  load 8 (dmem d) (addr (driverLocated d (W X64DriverEntryBytes.allocation)) (slot RAX 8)) = Some (U target) ->
  load 8 (dmem d) (addr (driverLocated d (W X64DriverEntryBytes.allocation)) (slot RAX 0)) = Some (U save) ->
  load 8 (dmem d) (callSP d) = Some old ->
  Direct 8 (State d (donePC b)) (State (returnedDriver d target save) target).
Proof.
  intros Code After Dest Save Mapped. set (need := W X64DriverEntryBytes.allocation).
  set (a := setReg d RCX (regs d RAX)). set (c := driverCached d need).
  set (e := driverLocated d need). set (f := setReg e RSI target).
  set (g := setReg f R15 save). set (h := driverRestored d need target save).
  unfold donePC.
  eapply (direct_step d (State a (offset (routeStart b) 45)) (route_42 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64,writeReg64. reflexivity. }
  eapply (direct_step a (State c (offset (routeStart b) 55)) (route_45 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite writeReg64. reflexivity. }
  eapply (direct_step c (State e (offset (routeStart b) 58)) (route_55 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite !readReg64,writeReg64. reflexivity. }
  eapply (direct_step e (State f (offset (routeStart b) 62)) (route_58 b) Code).
  { exact (actual_read e RSI (slot RAX 8) target _ _ Dest). }
  eapply (direct_step f (State g (offset (routeStart b) 65)) (route_62 b) Code).
  { exact (actual_read f R15 (slot RAX 0) save _ _ Save). }
  eapply (direct_step g (State h (offset (routeStart b) 68)) (route_65 b) Code).
  { intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64,writeReg64. reflexivity. }
  assert (back : forall x,
      regs x RSI = target -> load 8 (dmem x) (callSP x) = Some old ->
      Slice (routeStart b) routeOctets (dmem x) ->
      Slice (routeStart b) routeOctets (dmem (callState x target)) ->
      let y := callState x target in
      Direct 2 (State x (offset (routeStart b) 68))
        (State (setReg y RSP (add (regs y RSP) (W 8))) target)).
  { intros x Arg Load C D y.
    eapply (direct_step x (State y (offset (routeStart b) 69)) (route_68 b) C).
    { intro bits. unfold Effect. cbn [interp readOp]. rewrite readReg64, Arg.
      unfold writeMem. unfold callSP in Load. rewrite Load. reflexivity. }
    eapply (direct_step y (State (setReg y RSP (add (regs y RSP) (W 8))) target)
      (route_69 b) D).
    { exact (actual_ret y target _ _ (call_return_word x target)). }
    apply direct_end. }
  exact (back h eq_refl Mapped Code After).
Qed.

Lemma located d base save target :
  regs d R15 = address base -> DriverWords checkerTable base save target (dmem d) ->
  load 8 (dmem d) (addr (driverLocated d (W X64DriverEntryBytes.allocation)) (slot RAX 8)) = Some (U target) /\
  load 8 (dmem d) (addr (driverLocated d (W X64DriverEntryBytes.allocation)) (slot RAX 0)) = Some (U save).
Proof.
  intros Base Words.
  pose proof (@driver_located_reads checkerTable base save target d Base Words) as Reads.
  assert (Need : address (abiNeed checkerTable) = W X64DriverEntryBytes.allocation).
  { unfold address. rewrite checker_allocation. reflexivity. }
  rewrite Need in Reads. exact Reads.
Qed.

Lemma actual_done b G base size ip ni pp np sp d original target old r :
  0 <= b -> 2633170+b < wordModulus -> LayoutOk G ->
  AbiImageApart (checkerImage b) base size ip ni pp np sp ->
  HeapDisjointAddresses G (region (address sp) 8) ->
  LoadedImage (checkerImage b) (dmem d) ->
  load 8 (dmem d) (callSP d) = Some old ->
  DriverWords checkerTable base (regs original R15) target (dmem d) ->
  regs d RSP = address (sp+8) -> regs d R15 = address base ->
  regs d RBX = regs original RBX -> regs d R12 = regs original R12 ->
  regs d R13 = regs original R13 -> regs d R14 = regs original R14 ->
  regs d RBP = regs original RBP -> ProgramOutcome G r d ->
  let final := returnedDriver d target (regs original R15) in
  Direct 8 (State d (donePC b)) (State final target) /\
  Returned G sp original r final /\ LoadedImage (checkerImage b) (dmem final) /\
  regs final RAX = regs d RAX /\ regs final RDX = regs d RDX.
Proof.
  intros Low High Layout Apart Safe Image Mapped Words SP Base BX R12v R13v R14v BP Outcome final.
  destruct (located d base (regs original R15) target Base Words) as [Dest Save].
  assert (Slot : callSP d = address sp).
  { unfold callSP. rewrite SP, <- AguaLProtectedFinish.add_address_eight.
    exact (stack_round_trip (address sp)). }
  assert (After : LoadedImage (checkerImage b) (store 8 (dmem d) (callSP d) (U target))).
  { rewrite Slot. exact (stack_word_image b (dmem d) sp base size ip ni pp np target Apart Image). }
  split.
  - exact (done_slice b d target (regs original R15) old
      (route_slice b _ Low High Image) (route_slice b _ Low High After) Dest Save Mapped).
  - split; [|exact (conj After (conj eq_refl eq_refl))].
    unfold final,returnedDriver. constructor.
    + rewrite driver_finish_stack. exact SP.
    + reflexivity.
    + exact BX.
    + exact R12v.
    + exact R13v.
    + exact R14v.
    + exact BP.
    + apply driver_finish_outcome; [exact Layout|rewrite Slot; exact Safe|exact Outcome].
Qed.
End X64ReplyDone.
