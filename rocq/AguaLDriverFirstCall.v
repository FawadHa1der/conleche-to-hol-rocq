(** The first internal ca_start_a0 call satisfies the full incoming ABI.
    Its allocation is abiNeed, while the two saved driver words occupy the
    additional sixteen bytes of the actual external drvNeed allocation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLDriverEntry AguaLDriverEntryState AguaLDriverFirstState AguaLDriverFirstMemory.
Import ListNotations X64Words X64 X64MemoryOwnership X64CallHoare
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiCall AguaLAbiDescriptorValues
  AguaLDriverEntry AguaLDriverEntryState AguaLDriverFirstState AguaLDriverFirstMemory.
Unset Implicit Arguments.
Module AguaLDriverFirstCall.
Local Opaque Nat.pow abiSlot abiNeed.
Lemma driver_first_register d need target destination r : r<>RSP -> r<>RAX -> r<>R11 -> r<>R15 -> r<>R9 ->
  regs (driverFirstState d need target destination) r=regs d r.
Proof.
  intros SP AX V11 V15 V9; unfold driverFirstState; rewrite call_register by exact SP.
  destruct (driver_ready_registers d need target) as [_ [_ [_ Other]]]; apply Other; assumption.
Qed.
Lemma driver_first_setup d need target destination base ip n pp np :
  SetupRegisters (regs d) base ip n pp np ->
  SetupRegisters (regs (driverFirstState d need target destination)) base ip n pp np.
Proof.
  intros [Base Input InputLength Pins PinLength]; constructor;
    rewrite driver_first_register by discriminate; assumption.
Qed.
Lemma driver_first_size d need target destination : regs (driverFirstState d need target destination) R9=need.
Proof.
  unfold driverFirstState; rewrite call_register by discriminate.
  exact (proj1 (proj2 (driver_ready_registers d need target))).
Qed.
Local Opaque driverEntryReady driverFirstState.
Theorem driver_first_call t base size ip pp sp input pins target d destination :
  AbiCall base size ip pp sp input pins target d -> (drvNeed t<=size)%nat ->
  AbiCall base (abiNeed t) ip pp sp input pins destination
    (driverFirstState d (address (abiNeed t)) target destination).
Proof.
  intros Call Need.
  assert (Small:(abiNeed t<=size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  constructor.
  - apply driver_first_setup; exact (call_registers Call).
  - apply driver_first_size.
  - rewrite driver_first_stack; exact (call_stack Call).
  - intros i b At; eapply driver_first_input; eassumption.
  - intros i b At; eapply driver_first_pins; eassumption.
  - eapply driver_first_zero; eassumption.
  - pose proof (call_region_fit Call); lia.
  - exact (call_input_fit Call).
  - exact (call_pin_fit Call).
  - intros x X; specialize (call_input_region Call X); lia.
  - intros x X; specialize (call_pin_region Call X); lia.
  - exact (call_buffers Call).
  - rewrite <-(call_stack Call); apply driver_first_return.
  - intros x X; destruct (call_caller Call X) as [Owned [Away [In Pin]]].
    split; [|repeat split; try assumption; lia].
    exact (@driver_first_ownership t d base target destination Base (address x) Owned).
  - exact (call_stack_room Call).
  - exact (call_stack_fit Call).
Qed.
Print Assumptions driver_first_call.
End AguaLDriverFirstCall.
