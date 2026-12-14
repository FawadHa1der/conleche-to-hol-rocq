(** Transport loaded instruction bytes across setup, the register-save
    area and trampoline pushes. Separation suffices for the whole image,
    including the short branch and CALL immediately after the prologue. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64Abi X64DriverEntryBytes
  X64SetupStoreBytes X64CheckerEntryFrame X64CheckerCallBytes X64SetupTailBytes
  X64EnterPrologueBytes AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiCall
  AguaLAbiGlobalCell AguaLAbiModeSetup AguaLTrampolineInput AguaLTrampolineSave
  AguaLTrampolineSaveMemory AguaLTrampolinePushMemory AguaLTrampolinePushInput
  AguaLTrampolineSetupInput AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64Frames X64Abi X64DriverEntryBytes
  X64SetupStoreBytes X64CheckerEntryFrame X64CheckerCallBytes X64SetupTailBytes
  X64EnterPrologueBytes AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiCall
  AguaLAbiGlobalCell AguaLAbiModeSetup AguaLTrampolineInput AguaLTrampolineSave
  AguaLTrampolineSaveMemory AguaLTrampolinePushMemory AguaLTrampolinePushInput
  AguaLTrampolineSetupInput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckerCodeFrame.

Definition ClearOfSaves G sp q :=
  forall x, (tableEnd G <= x < tableEnd G + 32 \/ sp - 24 <= x < sp)%nat ->
    q <> address x.

Lemma prologue_frame G sp target d q :
  TrampolineInput G [] sp target d -> ClearOfSaves G sp q ->
  dmem (setupInput G 0 d) q=dmem d q.
Proof.
  intros Input Apart. rewrite setup_input_memory. unfold savedPushed.
  pose proof (input_stack_room Input) as Room.
  rewrite (@pushed_memory (saveState (layoutTable G) 0 d) sp (input_stack Input) Room).
  rewrite pushed_memory_outside.
  - rewrite (@save_memory G 0 d (input_count Input) (input_table Input)).
    apply quad_outside. intros [i [I Equal]]. rewrite address_offset in Equal.
    apply (Apart (tableEnd G + i)%nat); [left; lia|exact Equal].
  - intros [i [I Equal]]. rewrite address_offset in Equal.
    apply (Apart (sp - 24 + i)%nat); [right; lia|exact Equal].
Qed.

Theorem caller_bytes b d target base size ip pp sp input pins ready p xs :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  BytesAt (dmem d) p xs ->
  (forall i, (i < List.length xs)%nat -> OutsideCall base size sp (offset p i)) ->
  BytesAt (dmem ready) p xs.
Proof.
  intros Call Size Ready Loaded Apart i value At.
  assert (I : (i < List.length xs)%nat) by
    (apply nth_error_Some; rewrite At; discriminate).
  rewrite (checker_entry_frame b d target base size ip pp sp input pins ready _
    Call Size Ready (Apart i I)). exact (Loaded _ _ At).
Qed.

Lemma call_image_after_stack b G sp target d :
  TrampolineInput G [] sp target d ->
  BytesAt (dmem d) (burnPC b) checkerCallBytes ->
  (forall i, (i < 11)%nat -> ClearOfSaves G sp (offset (burnPC b) i)) ->
  BytesAt (dmem (setupInput G 0 d)) (burnPC b) checkerCallBytes.
Proof.
  intros Input Loaded Apart i value At.
  assert (I : (i < List.length checkerCallBytes)%nat) by
    (apply nth_error_Some; rewrite At; discriminate).
  rewrite (prologue_frame G sp target d _ Input (Apart i I)). exact (Loaded _ _ At).
Qed.

Lemma burn_address b : prologuePC b 51 = burnPC b.
Proof.
  rewrite prologue_address. unfold burnPC. f_equal. change (b + 1763474 + 51=b+1763525). lia.
Qed.
End X64CheckerCodeFrame.
Print Assumptions X64CheckerCodeFrame.caller_bytes.
Print Assumptions X64CheckerCodeFrame.call_image_after_stack.
