(** The first CALL overwrites only the original caller word. The saved
    driver words, compiler zero region, and both input buffers remain
    available with exactly the incoming ABI geometry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiMemoryFrame
  AguaLDriverEntry AguaLDriverEntryMemory AguaLDriverFirstState.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalGlobalRegions
  AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues AguaLAbiMemoryFrame
  AguaLDriverEntry AguaLDriverEntryMemory AguaLDriverFirstState.
Unset Implicit Arguments.
Module AguaLDriverFirstMemory.
Local Opaque Nat.pow abiSlot abiNeed driverEntryReady driverFirstState.
Lemma caller_word_coordinate sp x :
  (Z.of_nat (sp+8)<wordModulus)%Z -> (Z.of_nat x<wordModulus)%Z ->
  region (address sp) 8 (address x) -> (sp<=x<sp+8)%nat.
Proof.
  intros Stack X [j [J Same]]; rewrite address_offset in Same.
  apply address_injective in Same; lia.
Qed.
Theorem driver_first_external t base size ip pp sp input pins target d destination x :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t<=size)%nat ->
  (Z.of_nat x<wordModulus)%Z -> (x<base \/ base+size<=x)%nat ->
  ~(sp<=x<sp+8)%nat ->
  dmem (driverFirstState d (address (abiNeed t)) target destination) (address x)=dmem d (address x).
Proof.
  intros Call Need X Away Stack.
  rewrite driver_first_outside.
  - eapply driver_entry_outside; [exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|
      exact Need|exact (call_region_fit Call)|exact X|exact Away].
  - rewrite (call_stack Call); intro Here; apply Stack.
    eapply caller_word_coordinate; [exact (call_stack_fit Call)|exact X|exact Here].
Qed.
Theorem driver_first_zero t base size ip pp sp input pins target d destination :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t<=size)%nat ->
  ZeroRegion (dmem (driverFirstState d (address (abiNeed t)) target destination)) base (abiNeed t).
Proof.
  intros Call Need x X.
  pose proof (call_region_fit Call) as Fit.
  assert (Small:(abiNeed t<=size)%nat) by (unfold drvNeed in Need; lia).
  rewrite driver_first_outside.
  - eapply driver_entry_zero; [exact (setup_register_base _ _ _ _ _ _ (call_registers Call))|
      exact Need|exact Fit|exact (call_zero Call)|exact X].
  - rewrite (call_stack Call); intro Here.
    pose proof (caller_word_coordinate sp x (call_stack_fit Call) ltac:(lia) Here) as At.
    destruct (call_caller Call (x:=x) ltac:(lia)) as [_ [Away _]]; lia.
Qed.
Theorem driver_first_input t base size ip pp sp input pins target d destination i b :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t<=size)%nat -> nth_error input i=Some b ->
  dmem (driverFirstState d (address (abiNeed t)) target destination) (address (ip+i))=Some b.
Proof.
  intros Call Need At.
  assert (I:(i<length input)%nat) by (apply nth_error_Some; rewrite At; discriminate).
  pose proof (call_input_fit Call) as Fit.
  rewrite (driver_first_external t base size ip pp sp input pins target d destination (ip+i) Call Need).
  - exact (@call_input base size ip pp sp input pins target d Call i b At).
  - lia.
  - apply (call_input_region Call); lia.
  - intro Stack; destruct (call_caller Call (x:=(ip+i)%nat) ltac:(lia)) as [_ [_ [Away _]]]; apply Away; lia.
Qed.
Theorem driver_first_pins t base size ip pp sp input pins target d destination i b :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t<=size)%nat -> nth_error pins i=Some b ->
  dmem (driverFirstState d (address (abiNeed t)) target destination) (address (pp+i))=Some b.
Proof.
  intros Call Need At.
  assert (I:(i<length pins)%nat) by (apply nth_error_Some; rewrite At; discriminate).
  pose proof (call_pin_fit Call) as Fit.
  rewrite (driver_first_external t base size ip pp sp input pins target d destination (pp+i) Call Need).
  - exact (@call_pins base size ip pp sp input pins target d Call i b At).
  - lia.
  - apply (call_pin_region Call); lia.
  - intro Stack; destruct (call_caller Call (x:=(pp+i)%nat) ltac:(lia)) as [_ [_ [_ Away]]]; apply Away; lia.
Qed.
Print Assumptions driver_first_zero.
Print Assumptions driver_first_input.
Print Assumptions driver_first_pins.
End AguaLDriverFirstMemory.
