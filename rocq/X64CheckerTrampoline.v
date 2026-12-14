(** The byte-backed setup endpoint satisfies the existing trampoline and
    heap-representation contracts. The internal CALL returns to ca_start's
    continuation (image offset 55), not to the external caller destination.
    Loader assumptions and execution beyond ca_enter remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi X64DeclineBytes
  X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes X64SetupGuardBytes
  X64SetupGuardAbi X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver
  X64SetupTailBytes X64CheckerStoreImage X64CheckerSetup X64CheckerEntry
  AguaL AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiGlobalCell AguaLAbiInitialHeap
  AguaLAbiModeSetup AguaLAbiModeMemory AguaLAbiModeTrampoline AguaLTrampolineInput
  AguaLDriverEntryState AguaLDriverFirstState AguaLDriverFirstCall
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Memory X64Abi X64DeclineBytes
  X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes X64SetupGuardBytes
  X64SetupGuardAbi X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver
  X64SetupTailBytes X64CheckerStoreImage X64CheckerSetup X64CheckerEntry
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout
  AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiGlobalCell AguaLAbiInitialHeap
  AguaLAbiModeSetup AguaLAbiModeMemory AguaLAbiModeTrampoline AguaLTrampolineInput
  AguaLDriverEntryState AguaLDriverFirstState AguaLDriverFirstCall.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CheckerTrampoline.

Lemma checker_trampoline_args base ip ni pp np :
  args (layoutTable (abiLayout checkerTable base ip ni pp np)) = 43008.
Proof.
  change (args checkerTable = 43008).
  pose proof checker_mode_offset as Mode. unfold globOff in Mode.
  change (globBase checkerTable + 8 * 8 = 42976) in Mode.
  change (globBase checkerTable + 8 * 12 = 43008). lia.
Qed.

Local Opaque Nat.pow abiSlot abiNeed drvNeed abiFuelM checkerTable checkerGroups.

(** Reconcile the memory written by the concrete entry instructions with
    the independently proved symbolic first-call state. No equality of
    functions, flags or whole machine states is assumed. *)
Lemma called_first_memory b d target t base :
  regs d R8 = address base -> Z.of_nat (abiNeed t) = allocation ->
  dmem (called b d target) =
    dmem (driverFirstState d (address (abiNeed t)) target (imagePC b 55)).
Proof.
  intros Base Amount.
  assert (First : scratch d = address (base + abiNeed t)).
  { unfold scratch. rewrite Base, <- Amount. unfold add, address.
    rewrite !U_W, W_add_mod, Z.add_comm, W_add_mod, Z.add_comm, Nat2Z.inj_add.
    reflexivity. }
  assert (Second : returnSlot d = address (base + abiNeed t + 8)).
  { unfold returnSlot. rewrite First, address_offset. reflexivity. }
  rewrite driver_first_memory, (@driver_ready_memory d base (abiNeed t) target Base).
  change (callMemory b d target =
    store 8 (store 8 (store 8 (dmem d) (address (base + abiNeed t))
      (U (regs d R15))) (address (base + abiNeed t + 8)) (U target))
      (regs d RSP) (U (imagePC b 55))).
  unfold callMemory, entryMemory, saveMemory. now rewrite First, Second.
Qed.

Theorem called_abi_call b d target t base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t <= size)%nat ->
  Z.of_nat (abiNeed t) = allocation ->
  AbiCall base (abiNeed t) ip pp sp input pins (imagePC b 55) (called b d target).
Proof.
  intros Call Need Amount.
  pose proof (driver_first_call t base size ip pp sp input pins target d
    (imagePC b 55) Call Need) as First.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  pose proof (called_first_memory b d target t base Base Amount) as Memory.
  constructor.
  - destruct (call_registers Call) as [Base0 Input InputLength Pins PinLength].
    constructor; assumption.
  - change (W allocation = address (abiNeed t)). unfold address. now rewrite Amount.
  - exact (call_stack Call).
  - rewrite Memory. exact (call_input First).
  - rewrite Memory. exact (call_pins First).
  - rewrite Memory. exact (call_zero First).
  - exact (call_region_fit First).
  - exact (call_input_fit First).
  - exact (call_pin_fit First).
  - exact (call_input_region First).
  - exact (call_pin_region First).
  - exact (call_buffers First).
  - rewrite Memory. exact (call_return First).
  - rewrite Memory. exact (call_caller First).
  - exact (call_stack_room First).
  - exact (call_stack_fit First).
Qed.

Lemma checker_called_abi b d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  AbiCall base (abiNeed checkerTable) ip pp sp input pins (imagePC b 55)
    (called b d target).
Proof.
  intros Call Need. rewrite <- checker_entry_size in Need. apply Nat2Z.inj_le in Need.
  exact (called_abi_call b d target checkerTable base size ip pp sp input pins
    Call Need checker_allocation).
Qed.

Lemma checker_trampoline_layout d target base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  LayoutOk (abiLayout checkerTable base ip (List.length input) pp (List.length pins)).
Proof.
  intros Call Need. rewrite <- checker_entry_size in Need. apply Nat2Z.inj_le in Need.
  assert (Small : (abiNeed checkerTable <= size)%nat) by (rewrite driver_need_definition in Need; lia).
  eapply checker_abi_layout_valid.
  exact (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small).
Qed.

(** This endpoint lemma needs only the actual external call and the
    already proved setup result. In particular it assumes neither a
    trampoline-input record nor a source-to-memory relation. *)
Theorem checker_enter_represents b d target base size ip pp sp input pins ready :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) ready ->
  TrampolineInput (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    [] sp (imagePC b 55) ready /\
  MemRel (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
    (AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3)) (dmem ready).
Proof.
  intros Call Need Ready.
  pose proof (checker_called_abi b d target base size ip pp sp input pins Call Need) as First.
  split.
  - exact (mode_trampoline_input checkerTable base (abiNeed checkerTable) ip pp sp
      input pins (imagePC b 55) (called b d target) ready 8 (W 3)
      checker_abi_table_valid First (Nat.le_refl _) checker_mode_valid Ready).
  - exact (mode_setup_represents checkerTable base (abiNeed checkerTable) ip pp sp
      input pins (imagePC b 55) (called b d target) ready 8 (W 3)
      checker_abi_table_valid checker_abi_io_valid First (Nat.le_refl _) checker_mode_valid Ready).
Qed.

Lemma tail_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> tailRun b n P s -> tailRun b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [tailRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

Theorem checker_driver_to_trampoline b d target base size ip pp sp input pins :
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
      (fun final => pc final = enterPC b /\
        ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
          (called b d target) (machine final) /\
        TrampolineInput
          (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
          [] sp (imagePC b 55) (machine final) /\
        MemRel (abiLayout checkerTable base ip (List.length input) pp (List.length pins))
          (AguaL.setGlobal (initialHeap checkerTable input pins) 8 (W 3)) (dmem (machine final))) s)
    (State d (imagePC b 0)).
Proof.
  intros Call Size Input Pins Fits Code Mode Guard Stores Placement.
  pose proof (checker_driver_to_enter b d target base size ip pp sp input pins
    Call Size Input Pins Fits Code Mode Guard Stores Placement) as Run.
  eapply guard_post; [|exact Run]. intros s Tail.
  eapply tail_post; [|exact Tail]. intros final [At [Ready _]].
  split; [exact At|]. split; [exact Ready|].
  exact (checker_enter_represents b d target base size ip pp sp input pins
    (machine final) Call Size Ready).
Qed.
End X64CheckerTrampoline.
Print Assumptions X64CheckerTrampoline.called_abi_call.
Print Assumptions X64CheckerTrampoline.checker_enter_represents.
Print Assumptions X64CheckerTrampoline.checker_driver_to_trampoline.
