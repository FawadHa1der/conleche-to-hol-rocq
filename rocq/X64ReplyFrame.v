(** The outer return word and saved R15 are not check_a local slots.
    Track the concrete driver mask from entry to the dispatch using
    the original byte-backed setup and prologue. A single GPost over
    check_a then suffices to retain both caller frames. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Frames X64Abi
  X64DeclineBytes X64DriverEntryBytes X64CheckerSetup X64CheckerTrampoline
  X64CheckerEntryFrame X64CheckerCodeFrame X64CheckerCallInput
  X64CheckerCallBytes X64CheckModeRun X64CheckModeEntry
  X64ReaderAfterStores X64DriverNumericCheckA X64ReplyResult X64ReplyStatus X64ReplyFinish
  AguaLTable AguaLCompilerFuel AguaLCompileProgram AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalGlobalRegions AguaLStatementPost
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiDriverMask
  AguaLExternalMask AguaLDriverSavedWords AguaLDriverFirstState
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoreContents
  AguaLAbiDescriptorMemory AguaLAbiRomMemory AguaLAbiGlobalCell AguaLAbiModeSetup
  AguaLEntryArgumentLayout AguaLTrampolineInput AguaLTrampolineSetupInput
  AguaLTrampolineEntering AguaLTrampolineCaller AguaLTrampolineBurn
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Frames X64Abi
  X64DeclineBytes X64DriverEntryBytes X64CheckerSetup X64CheckerTrampoline
  X64CheckerEntryFrame X64CheckerCodeFrame X64CheckerCallInput
  X64CheckerCallBytes X64CheckModeRun X64CheckModeEntry
  X64ReaderAfterStores X64DriverNumericCheckA X64ReplyResult X64ReplyStatus X64ReplyFinish
  AguaLTable AguaLCompilerFuel AguaLCompileProgram AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalGlobalRegions AguaLStatementPost
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiDriverMask
  AguaLExternalMask AguaLDriverSavedWords AguaLDriverFirstState
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiStoreContents
  AguaLAbiDescriptorMemory AguaLAbiRomMemory AguaLAbiGlobalCell AguaLAbiModeSetup
  AguaLEntryArgumentLayout AguaLTrampolineInput AguaLTrampolineSetupInput
  AguaLTrampolineEntering AguaLTrampolineCaller AguaLTrampolineBurn.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyFrame.
Local Opaque Nat.pow checkerTable abiNeed abiVals modeHeap setupInput driverFirstState.

Lemma mask_cell base size q :
  (drvNeed checkerTable <= size)%nat -> Z.of_nat (base+size) < wordModulus ->
  DriverSavedMask checkerTable base q ->
  exists x, q = address x /\ (base+abiNeed checkerTable <= x < base+size)%nat.
Proof.
  intros Need Fit [i [I Eq]]. rewrite address_offset in Eq.
  exists (base+abiNeed checkerTable+i)%nat. split; [exact Eq|].
  unfold drvNeed in Need. lia.
Qed.

Lemma saved_base_distinct base size x :
  Z.of_nat (base+size) < wordModulus ->
  (base + abiNeed checkerTable <= x < base + size)%nat ->
  forall y, (base <= y < base+abiNeed checkerTable)%nat -> address x <> address y.
Proof.
  intros Fit X y Y Equal. apply address_injective in Equal; lia.
Qed.

Lemma mask_setup b d target base size ip pp sp input pins ready q :
  AbiCall base size ip pp sp input pins target d -> (drvNeed checkerTable <= size)%nat ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  DriverSavedMask checkerTable base q ->
  dmem ready q = dmem (called b d target) q.
Proof.
  intros Call Need Setup Mask.
  destruct (mask_cell base size q Need (call_region_fit Call) Mask) as [x [-> X]].
  pose proof (saved_base_distinct base size x (call_region_fit Call) X) as Away.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  assert (Called : regs (called b d target) R8 = address base) by exact Base.
  assert (Cell : setupAddress (called b d target) (abiGlobalOffset checkerTable 8) =
      address (base + abiGlobalOffset checkerTable 8)).
  { exact (@setup_cell_natural _ _ _ Called). }
  pose proof checker_allocation as Amount. unfold allocation in Amount.
  pose proof (abi_global_offset checkerTable 8) as Mode. rewrite checker_mode_offset in Mode.
  rewrite (mode_setup_memory _ _ _ _ _ Setup). unfold initializedMemory.
  rewrite setup_memory_outside.
  - rewrite Cell. apply store_word_frame. intros i I. rewrite address_offset.
    apply Away. lia.
  - intros j J. rewrite checker_store_count in J.
    apply Nat2Z.inj_lt in J. rewrite Nat2Z.inj_mul in J.
    change (Z.of_nat j < 42888) in J.
    rewrite (@setup_cell_natural _ _ _ Called), address_offset. apply Away. lia.
Qed.

Lemma mask_prologue base size ip pp sp input pins target d q :
  AbiCall base size ip pp sp input pins target d -> (drvNeed checkerTable <= size)%nat ->
  DriverSavedMask checkerTable base q ->
  ClearOfSaves (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) sp q.
Proof.
  intros Call Need Mask.
  destruct (mask_cell base size q Need (call_region_fit Call) Mask) as [x [-> X]].
  set (G := abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
  pose proof (@save_table_end G 0 eq_refl) as Limit.
  change (Z.of_nat base + (args checkerTable + 8*0) = Z.of_nat (tableEnd G)) in Limit.
  rewrite (proj2 (proj2 checker_return_info)) in Limit.
  pose proof checker_allocation as Amount. unfold allocation in Amount.
  intros y [Table|Stack].
  - apply (saved_base_distinct base size x (call_region_fit Call) X y). lia.
  - intro Equal. pose proof (call_region_fit Call) as Region.
    pose proof (call_stack_fit Call) as StackFit.
    destruct (call_caller Call (x:=y) ltac:(lia)) as [_ [Other _]].
    apply address_injective in Equal; lia.
Qed.

Lemma check_a_mask b d target base size ip pp sp input pins u v w a :
  AbiCall base size ip pp sp input pins target d -> (drvNeed checkerTable <= size)%nat ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  DriverWords checkerTable base (regs d R15) target (dmem (machine a)).
Proof.
  intros Call Need G [_ [Setup [Input _]]]
    [[_ [Exact Entered]] [[C _] [Branch [Layout _]]]].
  pose proof (@branch_execution _ _ _ _ _ _ _ Branch) as Mode.
  rewrite (@mode3_memory _ _ _ _ Mode), (@check_state _ _ _ _ _ _ _ _ _ C).
  assert (SP : U (regs (burned (machine v)) RSP) = Z.of_nat (stackHigh G)).
  { rewrite burned_frame by discriminate. exact (@entered_stack_value G _ _ _ _ _ _ _ Layout Entered). }
  pose proof (@entry_call_post G (burned (machine v)) (afterCall b) SP
    (abi_stack_call_room checkerTable base ip (List.length input) pp (List.length pins))) as Push.
  assert (Small : (abiNeed checkerTable <= size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (driver_saved_outside_layout checkerTable base size ip (List.length input) pp
    (List.length pins) checker_abi_table_valid (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small)
    Need) as Outside.
  eapply driver_words_frame; [exact (@memory_on_gpost G _ _ _ _ Outside (Nat.le_refl _) Push)|].
  rewrite burned_memory, Exact.
  assert (Kept : forall q, DriverSavedMask checkerTable base q ->
      dmem (setupInput G 0 (machine u)) q = dmem (called b d target) q).
  { intros q Mask. rewrite (prologue_frame G sp _ _ q Input
      (mask_prologue _ _ _ _ _ _ _ _ _ q Call Need Mask)).
    exact (mask_setup b d target base size ip pp sp input pins (machine u) q Call Need Setup Mask). }
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  assert (Saved : DriverWords checkerTable base (regs d R15) target (dmem (called b d target))).
  { rewrite (called_first_memory b d target checkerTable base Base checker_allocation).
    exact (@driver_first_saved checkerTable base size ip pp sp input pins target d
      (imagePC b 55) Call Need). }
  destruct Saved as [Lo Hi]. split.
  - rewrite <- Lo. apply load_ext. intros i I. apply Kept.
    exists i. split; [lia|reflexivity].
  - rewrite <- Hi. apply load_ext. intros i I. apply Kept.
    exists (8+i)%nat. split; [lia|rewrite !address_offset; f_equal; lia].
Qed.

Theorem finish_frames b d target base size ip pp sp input pins u v w a s r :
  AbiCall base size ip pp sp input pins target d -> (drvNeed checkerTable <= size)%nat ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  Status b G input pins s r ->
  CallerSaved G sp (machine u) (imagePC b 55) (machine s) /\
  DriverWords checkerTable base (regs d R15) target (dmem r).
Proof.
  intros Call Need G Entry Dispatch Frame Reply.
  pose proof (check_a_mask b d target base size ip pp sp input pins u v w a
    Call Need Entry Dispatch) as Words.
  destruct Entry as [_ [_ [Input _]]]. destruct Dispatch as [_ [_ [Branch _]]].
  split; [exact (inherited b G sp (machine u) _ _ a s Input Branch Frame)|].
  assert (Small : (abiNeed checkerTable <= size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (driver_saved_outside_layout checkerTable base size ip (List.length input) pp
    (List.length pins) checker_abi_table_valid (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small)
    Need) as Outside.
  pose proof (@memory_on_gpost G _ _ _ _ Outside (Nat.le_refl _) Frame) as A.
  pose proof (@memory_on_gpost G _ _ _ _ Outside (Nat.le_refl _) (st_frame _ _ _ _ _ _ Reply)) as B.
  exact (@driver_words_frame checkerTable base (regs d R15) target _ _
    (@memory_on_trans _ _ _ _ A B) Words).
Qed.
End X64ReplyFrame.
