(** Physical caller-to-store connection for the pinned ca_start entry.
    One placement premise separates the loaded code from the caller region
    and return word. It implies the individual frames for the saved words,
    mode cell and all descriptor stores. The encoding comparison is separate
    from the physical premises and mentions no execution result. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64DriverModeAbi X64SetupGuardBytes X64SetupGuardAbi X64SetupStoreBytes
  X64SetupStoreSequence AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiDescriptorMemory
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiMemoryFrame
  AguaLAbiGlobalCell AguaLAbiGlobalPreserve AguaLAbiRomMemory
  AguaLAbiHead AguaLAbiHeadOwned AguaLAbiModeCode.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Abi
  X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64DriverModeAbi X64SetupGuardBytes X64SetupGuardAbi X64SetupStoreBytes
  X64SetupStoreSequence AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiDescriptorMemory
  AguaLAbiStores AguaLAbiStoreStep AguaLAbiStoreMemory AguaLAbiMemoryFrame
  AguaLAbiGlobalCell AguaLAbiGlobalPreserve AguaLAbiRomMemory
  AguaLAbiHead AguaLAbiHeadOwned AguaLAbiModeCode.
Open Scope Z_scope.
Open Scope list_scope.
Set Implicit Arguments.
Module X64SetupStoreDriver.
Local Opaque Nat.pow abiSlot abiStack abiNeed.

Definition SetupCodeByte b gs suffix q :=
  (exists i, (i < 140)%nat /\ q = imagePC b i) \/
  (exists i, (i < 38)%nat /\ q = modePC b i) \/
  (exists i, (i < 39)%nat /\ q = guardPC b i) \/
  (exists i, (i < List.length (sequenceBytes gs ++ suffix))%nat /\
    q = offset (guardPC b 39) i).
Definition CodePlacement b base size sp gs suffix :=
  forall q x, SetupCodeByte b gs suffix q ->
    (base <= x < base + size \/ sp <= x < sp + 8)%nat -> q <> address x.

Unset Implicit Arguments.
Record DriverStoreCall (b:Z) (d:data) (target:word) (t:descriptorTable)
    (g base size ip pp sp:nat) (input pins:list byte)
    (gs:list StoreGroup) (suffix:list byte) : Prop := {
  ds_call : AbiCall base size ip pp sp input pins target d;
  ds_size : (drvNeed t <= size)%nat;
  ds_input : Z.of_nat (List.length input) < halfModulus;
  ds_pins : Z.of_nat (List.length pins) < halfModulus;
  ds_table : abiTabOk t = true;
  ds_amount : Z.of_nat (abiNeed t) = allocation;
  ds_offset : globOff t g = 42976;
  ds_global : (g < ng t)%nat;
  ds_bias : GuardFits b;
  ds_entry : CodeImage b (dmem d);
  ds_mode : ModeImage b (dmem d);
  ds_guard : GuardImage b (dmem d);
  ds_stores : BytesAt (dmem d) (guardPC b 39) (sequenceBytes gs ++ suffix);
  ds_placement : CodePlacement b base size sp gs suffix
}.
Arguments ds_call {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_size {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_input {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_pins {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_table {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_amount {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_offset {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_global {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_bias {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_entry {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_mode {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_guard {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_stores {b d target t g base size ip pp sp input pins gs suffix} _.
Arguments ds_placement {b d target t g base size ip pp sp input pins gs suffix} _.
Set Implicit Arguments.


Definition PrefixWord d a :=
  a = scratch d \/ a = returnSlot d \/ a = regs d RSP \/ a = modeCell d.

Lemma prefix_disjoint b d target t g base size ip pp sp input pins gs suffix
    (C : DriverStoreCall b d target t g base size ip pp sp input pins gs suffix) :
  forall a q j, PrefixWord d a -> SetupCodeByte b gs suffix q ->
    (j < 8)%nat -> q <> offset a j.
Proof.
  intros a q j Written Code J.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers (ds_call C))) as Base.
  pose proof (ds_size C) as Need. unfold drvNeed in Need.
  pose proof (ds_amount C) as Amount.
  assert (Scratch : scratch d = address (base + abiNeed t)).
  { unfold scratch. rewrite Base, <- Amount. unfold add, address.
    rewrite !U_W, W_add_mod, Z.add_comm, W_add_mod, Z.add_comm, Nat2Z.inj_add.
    reflexivity. }
  assert (CellOffset : Z.of_nat (abiGlobalOffset t g) = 42976).
  { rewrite abi_global_offset. exact (ds_offset C). }
  assert (Cell : modeCell d = address (base + abiGlobalOffset t g)).
  { unfold modeCell. rewrite Base, <- CellOffset. unfold address.
    rewrite U_W, W_add_mod, Nat2Z.inj_add. reflexivity. }
  unfold allocation in Amount.
  destruct Written as [-> | [-> | [-> | ->]]].
  - rewrite Scratch, address_offset. apply (ds_placement C); [exact Code|left; lia].
  - unfold returnSlot. rewrite Scratch, !address_offset.
    apply (ds_placement C); [exact Code|left; lia].
  - rewrite (call_stack (ds_call C)), address_offset.
    apply (ds_placement C); [exact Code|right; lia].
  - rewrite Cell, address_offset. apply (ds_placement C); [exact Code|left; lia].
Qed.

Lemma prefix_frames b d target t g base size ip pp sp input pins gs suffix
    (C : DriverStoreCall b d target t g base size ip pp sp input pins gs suffix) :
  PrefixCodeSafe b d /\ GuardSafe b d.
Proof.
  split.
  - intros a Written. split; intros i j I J.
    + eapply (prefix_disjoint C); [exact Written| |exact J].
      left. exists i. split; [exact I|reflexivity].
    + eapply (prefix_disjoint C); [exact Written| |exact J].
      right. left. exists i. split; [exact I|reflexivity].
  - intros a Written i j I J.
    eapply (prefix_disjoint C); [exact Written| |exact J].
    right. right. left. exists i. split; [exact I|reflexivity].
Qed.

Lemma keep_stores b d target t g base size ip pp sp input pins gs suffix
    (C : DriverStoreCall b d target t g base size ip pp sp input pins gs suffix)
    m a v :
  BytesAt m (guardPC b 39) (sequenceBytes gs ++ suffix) -> PrefixWord d a ->
  BytesAt (store 8 m a (U v)) (guardPC b 39) (sequenceBytes gs ++ suffix).
Proof.
  intros Loaded Written i x Cell. rewrite store_word_frame.
  - apply Loaded. exact Cell.
  - intros j J. eapply (prefix_disjoint C); [exact Written| |exact J].
    right. right. right. exists i. split; [|reflexivity].
    apply nth_error_Some. rewrite Cell. discriminate.
Qed.

Lemma matched_length off gs vs : SequenceMatches off gs vs ->
  List.length gs = List.length vs.
Proof.
  revert off vs. induction gs as [|g gs IH]; intros off [|v vs] Match;
    cbn [SequenceMatches] in Match; try contradiction; [reflexivity|].
  cbn [List.length]. f_equal. exact (IH _ _ (proj2 Match)).
Qed.

Lemma store_geometry b d target t g base size ip pp sp input pins gs suffix
    (C : DriverStoreCall b d target t g base size ip pp sp input pins gs suffix) :
  AbiGeom t base size ip (List.length input) pp (List.length pins).
Proof.
  apply (abi_call_geometry t _ _ _ _ _ _ _ _ _ (ds_call C)).
  pose proof (ds_size C) as Need. unfold drvNeed in Need. lia.
Qed.

Lemma store_separation b d target t g base size ip pp sp input pins gs suffix
    (C : DriverStoreCall b d target t g base size ip pp sp input pins gs suffix) u :
  SequenceMatches 0 gs (abiVals t) ->
  SetupResult b d target (State u (setupPC b)) ->
  StoresApart (headState t u) (guardPC b 39) 0 gs suffix.
Proof.
  intros Match Result i j k I J K.
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers (ds_call C))) as Base.
  unfold SetupResult in Result. cbn [machine] in Result.
  destruct Result as (_ & _ & _ & _ & _ & Other & _).
  assert (Ready : regs (headState t u) R8 = address base).
  { destruct (abi_head_fields t u) as [_ [_ [_ Registers]]].
    rewrite Registers, (Other R8) by discriminate. exact Base. }
  pose proof (@abi_values_within_region t base size ip (List.length input)
    pp (List.length pins) (ds_table C) (store_geometry C)) as Bound.
  rewrite (@matched_length 0 gs (abiVals t) Match) in I.
  change (offset (guardPC b 39) k <>
    offset (setupCell (regs (headState t u)) (0 + 8 * i)) j).
  rewrite (@setup_cell_natural _ _ _ Ready), address_offset. apply (ds_placement C).
  - right. right. right. exists k. split; [exact K|reflexivity].
  - left. lia.
Qed.

Unset Implicit Arguments.

(** At this cut the three store-execution inputs are derived at the *reached*
    state, including the effects of the previous four memory writes. *)
Theorem actual_driver_store_inputs b d target t g base size ip pp sp input pins gs suffix :
  DriverStoreCall b d target t g base size ip pp sp input pins gs suffix ->
  SequenceMatches 0 gs (abiVals t) ->
  guardRun b 24
    (fun s => exists u, SetupResult b d target (State u (setupPC b)) /\
      s = State (headState t u) (guardPC b 39) /\
      ModeEntered (abiGlobalOffset t g) (W 3) (called b d target) u /\
      BytesAt (dmem (headState t u)) (guardPC b 39) (sequenceBytes gs ++ suffix) /\
      StoresApart (headState t u) (guardPC b 39) 0 gs suffix /\
      SetupOwned 0 (abiVals t) (headState t u))
    (State d (imagePC b 0)).
Proof.
  intros C Match. destruct (prefix_frames C) as [Prefix Guard].
  destruct (abi_entry_frames b d target t g base size ip pp sp input pins
    (ds_call C) (ds_size C) (ds_amount C) (ds_offset C) Prefix) as [Large [Entry Frame]].
  assert (Limit : (abiNeed t <= size)%nat).
  { pose proof (ds_size C) as Need. unfold drvNeed in Need. lia. }
  destruct (abi_call_fits t base size ip pp sp input pins target d
    (ds_table C) (ds_call C) Limit (ds_input C) (ds_pins C)) as [_ [Input Pins]].
  eapply actual_driver_to_stores with (target := target);
    [exact (ds_bias C)|exact (ds_entry C)|exact (ds_mode C)|exact (ds_guard C)|
     exact Guard|exact Large|exact Entry|exact Frame|exact Input|exact Pins|].
  intros u Result. exists u. split; [exact Result|]. split.
  - unfold headState. now rewrite (ds_amount C).
  - split.
    + assert (Off : Z.of_nat (abiGlobalOffset t g) = 42976).
      { rewrite abi_global_offset. exact (ds_offset C). }
      exact (setup_result_mode b d target _ _ Off Result).
    + split.
      * destruct (abi_head_fields t u) as [Mem _]. rewrite Mem.
        unfold SetupResult in Result. cbn [machine] in Result.
        destruct Result as (_ & _ & _ & _ & _ & _ & _ & Bytes & _).
        rewrite Bytes. unfold callMemory, entryMemory, saveMemory.
        apply (keep_stores C); [|right; right; right; reflexivity].
        apply (keep_stores C); [|right; right; left; reflexivity].
        apply (keep_stores C); [|right; left; reflexivity].
        apply (keep_stores C); [exact (ds_stores C)|left; reflexivity].
      * split; [exact (store_separation C Match Result)|].
        apply setup_owned_head. apply (setup_result_owned b d target u t Result).
        exact (@setup_owned_from_zero t d base size ip (List.length input) pp
          (List.length pins) (ds_table C) (store_geometry C)
          (setup_register_base _ _ _ _ _ _ (call_registers (ds_call C)))
          (call_zero (ds_call C))).
Qed.

Lemma store_post n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> storeRun n P s -> storeRun n Q s.
Proof.
  intros Transfer. revert s. induction n as [|n IH]; intros s Path.
  - apply Transfer. exact Path.
  - cbn [storeRun] in Path |- *. eapply All_mono; [exact IH|exact Path].
Qed.

(** Execute the sequence. In addition to the abstract store frame,
    expose the physical descriptors, all ROM bytes and the saved mode. *)
Theorem actual_driver_store_sequence b d target t g base size ip pp sp input pins gs suffix :
  DriverStoreCall b d target t g base size ip pp sp input pins gs suffix ->
  SequenceMatches 0 gs (abiVals t) ->
  guardRun b 24
    (fun s => exists u, SetupResult b d target (State u (setupPC b)) /\
      s = State (headState t u) (guardPC b 39) /\
      ModeEntered (abiGlobalOffset t g) (W 3) (called b d target) u /\
      storeRun (sequenceSteps gs)
        (fun after =>
          pc after = offset (guardPC b 39) (List.length (sequenceBytes gs)) /\
          SetupStoresResult 0 (abiVals t) (headState t u) (machine after) /\
          BytesAt (dmem (machine after)) (pc after) suffix /\
          dmem (machine after) = initializedMemory (regs u) t (dmem u) /\
          AbiDescriptors (abiLayout t base ip (List.length input) pp (List.length pins))
            (dmem (machine after)) /\
          (forall i value, nth_error (rom t) i = Some value ->
            dmem (machine after)
              (address (romStart (abiLayout t base ip (List.length input)
                pp (List.length pins)) + i)) = Some value) /\
          load 8 (dmem (machine after)) (modeCell d) = Some 3) s)
    (State d (imagePC b 0)).
Proof.
  intros C Match.
  pose proof (actual_driver_store_inputs b d target t g base size ip pp sp input pins
    gs suffix C Match) as Prefix.
  eapply guard_post; [|exact Prefix].
  intros s [u [Result [At [Entered [Loaded [Apart Owned]]]]]].
  exists u. split; [exact Result|split; [exact At|split; [exact Entered|]]]. subst s.
  pose proof (actual_abi_store_sequence t gs (headState t u) (guardPC b 39) suffix
    Match Loaded Apart Owned) as Run.
  eapply store_post; [|exact Run].
  intros after [PC [Stores Code]].
  split; [exact PC|split; [exact Stores|split; [exact Code|]]].
  pose proof (setup_stores_memory Stores) as Memory.
  change (dmem (machine after) =
    initializedMemory (regs (headState t u)) t (dmem (headState t u))) in Memory.
  rewrite initialized_head_same in Memory. split; [exact Memory|]. rewrite Memory.
  unfold SetupResult in Result. cbn [machine] in Result.
  destruct Result as (_ & _ & _ & _ & _ & Other & _ & _ & Mode & _).
  assert (Registers : SetupRegisters (regs u) base ip (List.length input) pp (List.length pins)).
  { destruct (call_registers (ds_call C)) as [Base InP InL PinP PinL].
    constructor; rewrite Other by discriminate; assumption. }
  pose proof (setup_register_base _ _ _ _ _ _ Registers) as Base.
  split.
  - apply initialized_descriptors; [exact (ds_table C)|exact Registers].
  - split.
    + intros i value Cell. apply initialized_rom; [exact (ds_table C)|exact Base|exact Cell].
    + assert (Cell : modeCell d = setupAddress u (abiGlobalOffset t g)).
      { unfold setupAddress, modeCell.
        rewrite (Other R8) by discriminate. rewrite abi_global_offset, (ds_offset C).
        reflexivity. }
      rewrite Cell in Mode |- *.
      rewrite (@abi_global_setup_address t u base ip (List.length input)
        pp (List.length pins) g Base) in Mode |- *.
      rewrite (@initialized_global_same t (regs u) base size ip
        (List.length input) pp (List.length pins) (dmem u) g
        (ds_table C) (store_geometry C) Base (ds_global C)).
      exact Mode.
Qed.
Print Assumptions actual_driver_store_inputs.
Print Assumptions actual_driver_store_sequence.
End X64SetupStoreDriver.
