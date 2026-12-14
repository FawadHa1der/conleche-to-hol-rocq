(** Physical ABI inputs for the twenty-four decoded driver, mode and
    setup-guard steps. The residual Host begins at the first descriptor
    store, at ELF virtual address 0x199111. Its continuation keeps the
    mode-store contract relative to the actual state after CALL.
    Descriptor-store decoding, ELF loading and the hardware link remain
    explicit external obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Layout X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64DriverModeAbi X64SetupGuardBytes AguaLTable AguaLPhysicalLayout
  AguaLPhysicalGlobalRegions AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLAbiStores AguaLAbiStub AguaLAbiStoreStep AguaLAbiStoreMemory
  AguaLAbiMemoryFrame AguaLAbiGlobalCell AguaLAbiGlobalPreserve AguaLAbiHead
  AguaLAbiExecute AguaLAbiModeCode AguaLAbiModeSetup.
Import X64Words X64 X64Memory X64MemoryFrames X64Layout X64Abi X64DeclineBytes
  X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes X64DriverModeAbi
  X64SetupGuardBytes AguaLTable AguaLPhysicalLayout AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiStores AguaLAbiStub
  AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiMemoryFrame AguaLAbiGlobalCell
  AguaLAbiGlobalPreserve AguaLAbiHead AguaLAbiExecute AguaLAbiModeCode AguaLAbiModeSetup.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64SetupGuardAbi.
Local Opaque Nat.pow abiSlot abiNeed.

Lemma guard_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> guardRun b n P s -> guardRun b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [guardRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

Theorem actual_driver_guard_abi_setup b d target t g base size ip pp sp input pins :
  GuardFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) -> PrefixCodeSafe b d -> GuardSafe b d ->
  abiTabOk t = true -> Z.of_nat (abiNeed t) = allocation ->
  globOff t g = 42976 -> (g < ng t)%nat ->
  AbiCall base size ip pp sp input pins target d -> (drvNeed t <= size)%nat ->
  Z.of_nat (List.length input) < halfModulus -> Z.of_nat (List.length pins) < halfModulus ->
  guardRun b 24
    (fun s => exists u, SetupResult b d target (State u (setupPC b)) /\
      s = State (headState t u) (guardPC b 39) /\
      ModeEntered (abiGlobalOffset t g) (W 3) (called b d target) u /\
      forall program (h : Host program) site,
        Segment program site (storesCode 0 (abiVals t) ++ abiTail) ->
        addrOf h site = guardPC b 39 ->
        Eventually (hostExecutable h)
          (fun final => pc final = labels (hostExecutable h) "ca_enter" /\
            ModeSetupEntered t (abiGlobalOffset t g) (W 3) (called b d target) (machine final) /\
            load 8 (dmem (machine final)) (modeCell d) = Some 3) s)
    (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Guard PrefixSafe GuardSeparation Check Amount Off Global
    Call Need InputBound PinBound.
  destruct (abi_entry_frames b d target t g base size ip pp sp input pins
    Call Need Amount Off PrefixSafe) as [Large [Entry Frame]].
  assert (Limit : (abiNeed t <= size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (abi_call_geometry t base size ip pp sp input pins target d Call Limit) as Geometry.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  destruct (abi_call_fits t base size ip pp sp input pins target d
    Check Call Limit InputBound PinBound) as [_ [Input Pins]].
  assert (Owned : SetupOwned 0 (abiVals t) d).
  { eapply setup_owned_from_zero; [exact Check|exact Geometry|exact Base|exact (call_zero Call)]. }
  pose proof (actual_driver_setup_stores b d target t Fits Code Mode Guard GuardSeparation
    Large Entry Frame Input Pins Amount Owned) as Prefix.
  eapply guard_post; [|exact Prefix].
  intros s [u [Result [AtStores Continue]]].
  assert (CellOffset : Z.of_nat (abiGlobalOffset t g) = 42976).
  { rewrite abi_global_offset. exact Off. }
  pose proof (setup_result_mode b d target _ _ CellOffset Result) as Entered.
  cbn [machine] in Entered.
  exists u. split; [exact Result|split; [exact AtStores|split; [exact Entered|]]].
  intros program h site SegmentAt Link.
  eapply eventually_weaken; [|exact (Continue program h site SegmentAt Link)].
  intros final [AtEnter Executed]. split; [exact AtEnter|].
  pose proof (mode_setup_fields t _ _ _ _ _ Entered Executed) as Ready.
  split; [exact Ready|].
  rewrite (mode_setup_memory _ _ _ _ _ Ready).
  assert (ReadyBase : regs (called b d target) R8 = address base) by exact Base.
  assert (Cell : setupAddress (called b d target) (abiGlobalOffset t g) = modeCell d).
  { unfold setupAddress. rewrite CellOffset. reflexivity. }
  rewrite <- Cell.
  rewrite (@abi_global_setup_address t (called b d target) base ip (List.length input)
    pp (List.length pins) g ReadyBase).
  rewrite (@initialized_global_same t (regs (called b d target)) base size ip
    (List.length input) pp (List.length pins) _ g Check Geometry ReadyBase Global).
  rewrite load_store_word. reflexivity.
Qed.
Print Assumptions actual_driver_guard_abi_setup.
End X64SetupGuardAbi.
