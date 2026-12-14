(** Success path from ca_start through the first mode call to ca_enter.
    Loaded code, physical caller facts, layout separation and the scalar
    instruction semantics are explicit. No Host, store result, mode
    execution or jump-to-entry hypothesis occurs in the premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi X64DeclineBytes X64DeclineUnified
  X64DriverEntryBytes X64DriverModeBytes X64SetupGuardBytes X64SetupGuardAbi
  X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerStores X64CheckerSetup
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiHead AguaLAbiTail AguaLAbiExecute AguaLAbiGlobalCell AguaLAbiModeSetup
  AguaLAbiDescriptorMemory AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Memory X64Abi X64DeclineBytes X64DeclineUnified
  X64DriverEntryBytes X64DriverModeBytes X64SetupGuardBytes X64SetupGuardAbi
  X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerStores X64CheckerSetup
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiHead AguaLAbiTail AguaLAbiExecute AguaLAbiGlobalCell AguaLAbiModeSetup
  AguaLAbiDescriptorMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckerEntry.
Local Opaque checkerTable checkerGroups guardRun tailRun sequenceBytes sequenceSteps.

Lemma checker_tail_link b :
  offset (guardPC b 39) (List.length (sequenceBytes checkerGroups)) = tailPC b.
Proof.
  assert (Extent : Z.of_nat (List.length (sequenceBytes checkerGroups)) = 87904).
  { rewrite checker_store_extent. vm_compute. reflexivity. }
  unfold offset,tailPC. rewrite Extent, guard_address, U_W, W_add_mod.
  f_equal. change (b + 1675498 + 39 + 87904 = b + 1763441). lia.
Qed.

Theorem checker_driver_to_enter b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d ->
  driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus ->
  Z.of_nat (List.length pins) < halfModulus ->
  GuardFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) ->
  BytesAt (dmem d) (guardPC b 39) (sequenceBytes checkerGroups ++ tailBytes) ->
  CodePlacement b base size sp checkerGroups tailBytes ->
  guardRun b 24
    (fun s => tailRun b (10901 + 3)%nat
      (fun final =>
        pc final = enterPC b /\
        ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
          (called b d target) (machine final) /\
        AbiDescriptors
          (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
          (dmem (machine final)) /\
        (forall i value, nth_error (rom checkerTable) i = Some value ->
          dmem (machine final)
            (address (romStart (abiLayout checkerTable base ip (List.length input)
              pp (List.length pins)) + i)) = Some value) /\
        load 8 (dmem (machine final)) (modeCell d) = Some 3) s)
    (State d (imagePC b 0)).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement.
  rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
  assert (C : DriverStoreCall b d target checkerTable 8 base size ip pp sp input pins
    checkerGroups tailBytes).
  { constructor; [exact Call|exact Size|exact Input|exact Pins|exact checker_abi_table_valid|
      exact checker_allocation|exact checker_mode_offset|exact checker_mode_valid|
      exact Fits|exact Code|exact Mode|exact Guard|exact Stores|exact Placement]. }
  pose proof (actual_driver_store_sequence b d target checkerTable 8 base size ip pp sp
    input pins checkerGroups tailBytes C checker_groups_match) as Prefix.
  eapply guard_post; [|exact Prefix].
  intros s [u [_ [_ [Entered Run]]]].
  rewrite <- checker_instruction_count. eapply continue_stores; [exact Run|].
  intros [stored here] [At [Written [Loaded [_ [Fields [Rom Cell]]]]]].
  cbn [pc machine] in At, Written, Loaded, Fields, Rom, Cell.
  rewrite checker_tail_link in At. subst here. apply actual_tail; [exact Loaded|].
  split; [reflexivity|]. split.
  - apply (mode_setup_fields checkerTable _ _ _ _ _ Entered).
    apply stores_tail_fields. exact Written.
  - split; [exact Fields|]. split; [exact Rom|exact Cell].
Qed.
End X64CheckerEntry.
Print Assumptions X64CheckerEntry.checker_driver_to_enter.
