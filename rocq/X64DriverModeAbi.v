(** Connect the byte execution of ca_start and ca_start_a0 with the
    existing ABI mode-store contract. The first theorem uses only the
    original byte execution premises. The last theorem obtains the memory
    preconditions from the external ABI and continues from the exact
    ca_setup PC under the existing Host and setup-segment assumptions.
    Byte decoding of the setup body and the loader/ISA links remain open. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64MemoryOwnership X64RegFrame X64Layout X64Abi X64DeclineBytes X64DeclineUnified
  X64DriverEntryBytes X64DriverModeBytes AguaLTable AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLPhysicalGlobalRegions AguaLAbiLayout AguaLAbiCall
  AguaLAbiDescriptorValues AguaLAbiStores AguaLAbiStub AguaLAbiStoreStep
  AguaLAbiStoreMemory AguaLAbiMemoryFrame AguaLAbiGlobalCell AguaLAbiGlobalPreserve
  AguaLAbiHead AguaLAbiExecute AguaLAbiModeCode AguaLAbiModeSetup.
Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64RegFrame
  X64Layout X64Abi X64DeclineBytes X64DeclineUnified X64DriverEntryBytes
  X64DriverModeBytes AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalGlobalRegions AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLAbiStores AguaLAbiStub AguaLAbiStoreStep AguaLAbiStoreMemory
  AguaLAbiMemoryFrame AguaLAbiGlobalCell AguaLAbiGlobalPreserve AguaLAbiHead
  AguaLAbiExecute AguaLAbiModeCode AguaLAbiModeSetup.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64DriverModeAbi.
Local Opaque Nat.pow abiSlot abiNeed.

Lemma run_post b n (P Q : state -> Prop) s :
  (forall u, P u -> Q u) -> run b n P s -> run b n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [run] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

(** The initial state for ModeEntered is the callee's state after CALL.
    Comparing against the external state would incorrectly hide the saved
    words, the new return address, and the R9, R11 and R15 changes. *)
Lemma setup_result_mode b d target off s :
  Z.of_nat off = 42976 -> SetupResult b d target s ->
  ModeEntered off (W 3) (called b d target) (machine s).
Proof.
  intros Offset Result.
  destruct Result as (_ & _ & V9 & V11 & V15 & Other & Vectors & Bytes & _).
  assert (Cell : setupAddress (called b d target) off = modeCell d).
  { unfold setupAddress. rewrite Offset. reflexivity. }
  constructor.
  - constructor.
    + intros r Away. unfold oneReg in Away.
      destruct r; try contradiction; try exact V9; try exact V11; try exact V15;
        rewrite Other by discriminate; reflexivity.
    + intros q Outside. rewrite Bytes. apply store_word_frame.
      intros j J At. apply Outside. rewrite Cell. exists j. split; assumption.
    + exact Vectors.
  - rewrite Cell, Bytes. reflexivity.
Qed.

Theorem actual_driver_mode_entered b d target :
  ModeFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  driverNeed <= U (regs d R9) -> EntryMemory b d target -> ModeFrame b d ->
  run b 17
    (fun s => SetupResult b d target s /\
      ModeEntered (Z.to_nat 42976) (W 3) (called b d target) (machine s))
    (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Large Entry Frame.
  eapply run_post with (P := SetupResult b d target).
  - intros s Result. split; [exact Result|].
    apply setup_result_mode; [apply Z2Nat.id; lia|exact Result].
  - apply actual_driver_reaches_setup; assumption.
Qed.

(** The external AbiCall has no code mapping. State the separation of the
    four written words from both loaded instruction slices independently. *)
Definition PrefixCodeSafe b d :=
  forall a, a = scratch d \/ a = returnSlot d \/ a = regs d RSP \/ a = modeCell d ->
    codeApart b a /\ modeApart b a.

Lemma mapped_region_word base size ip pp sp input pins target d x :
  AbiCall base size ip pp sp input pins target d ->
  (base <= x /\ x + 8 <= base + size)%nat ->
  (exists old, load 8 (dmem d) (address x) = Some old) /\
  DisjointWords (address x) (regs d RSP).
Proof.
  intros Call Bounds. split.
  - apply load_owned. intros i I. rewrite address_offset.
    exists (B 0). apply (call_zero Call). lia.
  - rewrite (call_stack Call). intros i j I J Equal.
    rewrite !address_offset in Equal.
    pose proof (call_region_fit Call) as Region.
    pose proof (call_stack_fit Call) as Stack.
    apply address_injective in Equal; [|lia|lia].
    destruct (call_caller Call (x := (sp + j)%nat) ltac:(lia)) as [_ [Outside _]].
    lia.
Qed.

Lemma abi_entry_frames b d target t g base size ip pp sp input pins :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t <= size)%nat ->
  Z.of_nat (abiNeed t) = allocation -> globOff t g = 42976 ->
  PrefixCodeSafe b d ->
  driverNeed <= U (regs d R9) /\ EntryMemory b d target /\ ModeFrame b d.
Proof.
  intros Call Need Amount Off Safe. unfold drvNeed in Need.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  assert (CellOffset : Z.of_nat (abiGlobalOffset t g) = 42976).
  { rewrite abi_global_offset. exact Off. }
  assert (First : scratch d = address (base + abiNeed t)).
  { unfold scratch. rewrite Base, <- Amount. unfold add, address.
    rewrite !U_W, W_add_mod, Z.add_comm, W_add_mod, Z.add_comm, Nat2Z.inj_add.
    reflexivity. }
  assert (Second : returnSlot d = address (base + abiNeed t + 8)).
  { unfold returnSlot. rewrite First, address_offset. reflexivity. }
  assert (Cell : modeCell d = address (base + abiGlobalOffset t g)).
  { unfold modeCell. rewrite Base, <- CellOffset. unfold address.
    rewrite U_W, W_add_mod, Nat2Z.inj_add. reflexivity. }
  unfold allocation in Amount.
  pose proof (mapped_region_word base size ip pp sp input pins target d
    (base + abiNeed t)%nat Call ltac:(lia)) as A.
  pose proof (mapped_region_word base size ip pp sp input pins target d
    (base + abiNeed t + 8)%nat Call ltac:(lia)) as B0.
  pose proof (mapped_region_word base size ip pp sp input pins target d
    (base + abiGlobalOffset t g)%nat Call ltac:(lia)) as C.
  rewrite <- First in A. rewrite <- Second in B0. rewrite <- Cell in C.
  destruct A as [Own1 Sep1]. destruct B0 as [Own2 Sep2]. destruct C as [Own3 Sep3].
  destruct (Safe (scratch d) ltac:(left; reflexivity)) as [D1 M1].
  destruct (Safe (returnSlot d) ltac:(right; left; reflexivity)) as [D2 M2].
  destruct (Safe (regs d RSP) ltac:(right; right; left; reflexivity)) as [DS MS].
  destruct (Safe (modeCell d) ltac:(right; right; right; reflexivity)) as [D3 M3].
  split.
  - pose proof (call_region_fit Call). rewrite (call_size Call), address_value by lia.
    unfold driverNeed. lia.
  - split.
    + constructor; try assumption. rewrite (call_stack Call). exact (call_return Call).
    + constructor; assumption.
Qed.

Lemma called_setup_owned b d target t : SetupOwned 0 (abiVals t) d ->
  SetupOwned 0 (abiVals t) (called b d target).
Proof.
  intros Own i I.
  change (exists old, load 8 (callMemory b d target)
    (setupAddress d (0 + 8 * i)%nat) = Some old).
  unfold callMemory, entryMemory, saveMemory.
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|apply Own; exact I].
Qed.

(** Physical ABI inputs suffice for the entry and mode-store steps. At
    ca_setup, require a Host segment whose first byte address is the actual
    jump destination. The setup theorem consumes the state reached by the
    first seventeen steps. Its stores retain the selected mode global. *)
Theorem actual_driver_abi_setup b d target t g base size ip pp sp input pins :
  ModeFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  PrefixCodeSafe b d -> abiTabOk t = true ->
  Z.of_nat (abiNeed t) = allocation -> globOff t g = 42976 -> (g < ng t)%nat ->
  AbiCall base size ip pp sp input pins target d -> (drvNeed t <= size)%nat ->
  Z.of_nat (List.length input) < halfModulus -> Z.of_nat (List.length pins) < halfModulus ->
  run b 17
    (fun s => SetupResult b d target s /\
      ModeEntered (abiGlobalOffset t g) (W 3) (called b d target) (machine s) /\
      forall program (h : Host program) site,
        Segment program site (abiStub t) -> addrOf h site = setupPC b ->
        Eventually (hostExecutable h)
          (fun final => pc final = labels (hostExecutable h) "ca_enter" /\
            ModeSetupEntered t (abiGlobalOffset t g) (W 3) (called b d target) (machine final) /\
            load 8 (dmem (machine final)) (modeCell d) = Some 3) s)
    (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Safe Check Amount Off Global Call Need InputBound PinBound.
  destruct (abi_entry_frames b d target t g base size ip pp sp input pins
    Call Need Amount Off Safe) as [Large [Entry Frame]].
  assert (Limit : (abiNeed t <= size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Limit) as Geometry.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  assert (ReadyBase : regs (called b d target) R8 = address base) by exact Base.
  assert (ReadyFits : SetupFits t (called b d target)).
  { destruct (abi_call_fits t _ _ _ _ _ _ _ _ _ Check Call Limit InputBound PinBound)
      as [_ [Input Pins]].
    unfold SetupFits, HeadFitsW. rewrite Amount.
    split; [apply Z.le_refl|split; [exact Input|exact Pins]]. }
  assert (ReadyOwn : SetupOwned 0 (abiVals t) (called b d target)).
  { apply called_setup_owned.
    eapply setup_owned_from_zero; [exact Check|exact Geometry|exact Base|exact (call_zero Call)]. }
  eapply run_post with (P := SetupResult b d target).
  - intros [written here] Result. split; [exact Result|].
    assert (CellOffset : Z.of_nat (abiGlobalOffset t g) = 42976).
    { rewrite abi_global_offset. exact Off. }
    pose proof (setup_result_mode b d target _ _ CellOffset Result) as Entered.
    cbn [machine] in Entered. split; [exact Entered|].
    intros program h site SegmentAt Link.
    pose proof (proj1 Result) as At. cbn [pc] in At. subst here. rewrite <- Link.
    pose proof (mode_setup_fits t _ _ _ _ Entered ReadyFits) as WrittenFits.
    pose proof (mode_setup_owned t _ _ _ _ Entered ReadyOwn) as WrittenOwn.
    eapply (@setup_execute_correct t written WrittenFits WrittenOwn program h site written _);
      [exact SegmentAt|reflexivity|].
    intros ready Executed. apply Ev_done. split; [reflexivity|].
    pose proof (mode_setup_fields t _ _ _ _ _ Entered Executed) as Ready.
    split; [exact Ready|]. cbn [machine].
    rewrite (mode_setup_memory _ _ _ _ _ Ready).
    assert (Cell : setupAddress (called b d target) (abiGlobalOffset t g) = modeCell d).
    { unfold setupAddress. rewrite CellOffset. reflexivity. }
    rewrite <- Cell.
    rewrite (@abi_global_setup_address t (called b d target) base ip (List.length input)
      pp (List.length pins) g ReadyBase).
    rewrite (@initialized_global_same t (regs (called b d target)) base size ip
      (List.length input) pp (List.length pins) _ g Check Geometry ReadyBase Global).
    rewrite load_store_word. reflexivity.
  - apply actual_driver_reaches_setup; assumption.
Qed.
Print Assumptions actual_driver_mode_entered.
Print Assumptions actual_driver_abi_setup.
End X64DriverModeAbi.
