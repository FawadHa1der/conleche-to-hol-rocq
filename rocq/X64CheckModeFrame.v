(** Any loaded code separated from the allocation and external caller
    stack survives every successful dispatch step. This includes the
    internal return-address push into the ConAgua stack. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64CallHoare X64Abi
  X64DeclineBytes X64DriverEntryBytes X64SetupStoreBytes X64CheckerSetup
  X64CheckerEntryFrame X64CheckerTrampoline X64CheckerCallBytes X64CheckerCallInput
  X64CheckerCodeFrame AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLEntryCallPush AguaLTrampolineEntering AguaLTrampolineBurn
  AguaLTrampolineSetupInput AguaLAbiLayout AguaLAbiRegionMemory AguaLAbiCallerLayout
  AguaLAbiCall AguaLAbiGlobalCell AguaLAbiModeSetup AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Memory X64Frames X64CallHoare X64Abi
  X64DeclineBytes X64DriverEntryBytes X64SetupStoreBytes X64CheckerSetup
  X64CheckerEntryFrame X64CheckerTrampoline X64CheckerCallBytes X64CheckerCallInput
  X64CheckerCodeFrame AguaLCompilerFuel AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLProtectedMemory AguaLEntryCallPush AguaLTrampolineEntering AguaLTrampolineBurn
  AguaLTrampolineSetupInput AguaLAbiLayout AguaLAbiRegionMemory AguaLAbiCallerLayout
  AguaLAbiCall AguaLAbiGlobalCell AguaLAbiModeSetup.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckModeFrame.
Local Opaque Nat.pow abiSlot abiStack abiNeed checkerTable.

Definition CodeOutside base size sp q :=
  forall x, (base <= x < base + size \/ sp - 24 <= x < sp + 8)%nat ->
    q <> address x.

Lemma call_push_frame G fd sp original ret m before next q :
  LayoutOk G -> (stackLow G + 8 <= stackHigh G)%nat ->
  Entered G fd [] sp original ret m before ->
  ~ InStack G (Z.to_nat (U q)) ->
  dmem (callState (burned before) next) q = dmem before q.
Proof.
  intros Layout Room Entry Outside.
  assert (Stack : U (regs (burned before) RSP) = Z.of_nat (stackHigh G)).
  { rewrite burned_frame by discriminate.
    exact (@entered_stack_value G fd [] sp original ret m before Layout Entry). }
  rewrite <- (burned_memory before).
  unfold callState. cbn [setMem setReg dmem]. apply store_word_frame.
  intros i I Eq. apply Outside.
  eapply entry_call_region; [exact Stack|exact Room|exists i; split; assumption].
Qed.

Theorem dispatch_code_frame b d target base size ip pp sp input pins ready fd m before final q :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  before = setupInput G 0 ready ->
  Entered G fd [] sp ready (imagePC b 55) m before ->
  CheckerCallResult b G fd sp ready (imagePC b 55) m before final ->
  CodeOutside base size sp q ->
  dmem (machine final) q = dmem d q.
Proof.
  intros Call Size Mode G Before Entry Result Apart.
  destruct Result as [_ State _ _ _ _ _ _ _ _ _]. rewrite State.
  destruct (checker_enter_represents b d target base size ip pp sp input pins ready
    Call Size Mode) as [Input _].
  assert (Small : (abiNeed checkerTable <= size)%nat).
  { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
    unfold drvNeed in Size. lia. }
  pose proof (abi_call_geometry checkerTable base size ip pp sp input pins
    target d Call Small) as Geometry.
  assert (Outside : ~ InStack G (Z.to_nat (U q))).
  { intro Stack. apply (Apart (Z.to_nat (U q))).
    - left. exact (@abi_stack_region checkerTable base size ip (List.length input)
        pp (List.length pins) _ checker_abi_table_valid Geometry Stack).
    - symmetry. apply address_coordinate. }
  rewrite (call_push_frame G fd sp ready (imagePC b 55) m before (afterCall b) q
    (checker_trampoline_layout d target base size ip pp sp input pins Call Size)
    (abi_stack_call_room checkerTable base ip (List.length input) pp (List.length pins))
    Entry Outside).
  rewrite Before. rewrite (prologue_frame G sp (imagePC b 55) ready q Input).
  - apply (checker_entry_frame b d target base size ip pp sp input pins ready q Call Size Mode).
    intros x X. apply (Apart x). destruct X as [Region|Slot]; [left;exact Region|right;lia].
  - intros x X. apply (Apart x). destruct X as [Save|Push].
    + left. exact (abi_save_inside checkerTable base size ip (List.length input)
        pp (List.length pins) x checker_abi_table_valid Geometry Save).
    + right. lia.
Qed.
End X64CheckModeFrame.
Print Assumptions X64CheckModeFrame.dispatch_code_frame.
