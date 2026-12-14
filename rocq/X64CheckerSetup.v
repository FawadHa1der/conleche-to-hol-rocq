(** Instantiate the guarded driver at the generated checker table. MODE is
    global 8 in ConAgua/Arena/Globals.lean. The descriptor layout, guard
    immediate and address of the mode store now follow from that table. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Layout X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64DriverModeAbi X64SetupGuardBytes X64SetupGuardAbi
  AguaLTable AguaLAbiLayout AguaLAbiCall AguaLAbiGlobalCell AguaLAbiHead
  AguaLAbiStores AguaLAbiStub AguaLAbiModeCode AguaLAbiModeSetup AguaLAbiBinaryValues
  AguaCheckerTable AguaCheckerAbi.
Import X64Words X64 X64Memory X64Layout X64Abi X64DeclineBytes X64DeclineUnified
  X64DriverEntryBytes X64DriverModeBytes X64DriverModeAbi X64SetupGuardBytes
  X64SetupGuardAbi AguaLTable AguaLAbiLayout AguaLAbiCall AguaLAbiGlobalCell
  AguaLAbiHead AguaLAbiStores AguaLAbiStub AguaLAbiModeCode AguaLAbiModeSetup
  AguaLAbiBinaryValues.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckerSetup.

Lemma checker_allocation : Z.of_nat (abiNeed checkerTable) = allocation.
Proof.
  unfold abiNeed. rewrite Nat2Z.inj_mul, abi_slot_value. vm_compute. reflexivity.
Qed.

Lemma checker_entry_size : Z.of_nat (drvNeed checkerTable) = driverNeed.
Proof.
  unfold drvNeed. rewrite Nat2Z.inj_add, checker_allocation. reflexivity.
Qed.

Lemma checker_mode_offset : globOff checkerTable 8 = 42976.
Proof. vm_compute. reflexivity. Qed.

Lemma checker_mode_valid : (8 < ng checkerTable)%nat.
Proof. change (8 < 12)%nat. lia. Qed.

Lemma checker_store_count : List.length (abiVals checkerTable) = 5361%nat.
Proof.
  rewrite <- (map_length liftSetup), <- abi_values_binary.
  vm_compute. reflexivity.
Qed.

Local Opaque abiNeed drvNeed abiVals checkerTable.
Theorem checker_driver_to_setup b d target base size ip pp sp input pins :
  GuardFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) -> PrefixCodeSafe b d -> GuardSafe b d ->
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  Z.of_nat (List.length input) < halfModulus -> Z.of_nat (List.length pins) < halfModulus ->
  guardRun b 24
    (fun s => exists u, SetupResult b d target (State u (setupPC b)) /\
      s = State (headState checkerTable u) (guardPC b 39) /\
      ModeEntered (abiGlobalOffset checkerTable 8) (W 3) (called b d target) u /\
      forall program (h : Host program) site,
        Segment program site (storesCode 0 (abiVals checkerTable) ++ abiTail) ->
        addrOf h site = guardPC b 39 ->
        Eventually (hostExecutable h)
          (fun final => pc final = labels (hostExecutable h) "ca_enter" /\
            ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
              (called b d target) (machine final) /\
            load 8 (dmem (machine final)) (modeCell d) = Some 3) s)
    (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Guard PrefixSafe Safe Call Bound Input Pins.
  rewrite <- checker_entry_size in Bound. apply Nat2Z.inj_le in Bound.
  exact (actual_driver_guard_abi_setup b d target checkerTable 8 base size ip pp sp input pins
    Fits Code Mode Guard PrefixSafe Safe checker_abi_table_valid checker_allocation
    checker_mode_offset checker_mode_valid Call Bound Input Pins).
Qed.
End X64CheckerSetup.
Print Assumptions X64CheckerSetup.checker_driver_to_setup.
Print Assumptions X64CheckerSetup.checker_store_count.
