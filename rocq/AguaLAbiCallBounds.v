(** The machine guards are equivalent to the natural-coordinate resource
    bounds of a real incoming ABI call. No extra successful-path assumption. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLPhysicalLayout AguaLAbiLayout AguaLAbiHead
  AguaLAbiWordLimits AguaLAbiDescriptorValues AguaLAbiCall.
Import ListNotations X64Words X64 AguaLPhysicalLayout AguaLAbiLayout AguaLAbiHead
  AguaLAbiWordLimits AguaLAbiDescriptorValues AguaLAbiCall.
Unset Implicit Arguments.
Module AguaLAbiCallBounds.
Local Opaque Nat.pow abiNeed.
Theorem abi_fits_call t base size inputPointer pinPointer sp input pins target original :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target original -> SetupFits t original ->
  (abiNeed t<=size)%nat /\ (Z.of_nat (List.length input)<halfModulus)%Z /\ (Z.of_nat (List.length pins)<halfModulus)%Z.
Proof.
  intros Check Call [Size [Input Pins]]; pose proof (call_region_fit Call) as Region.
  pose proof (call_input_fit Call) as InputFit; pose proof (call_pin_fit Call) as PinFit.
  destruct (call_registers Call) as [Base In InLength Pin PinLength].
  rewrite abi_need_unsigned in Size by exact Check; rewrite (call_size Call),address_value in Size by lia.
  apply unsigned_nonnegative_signed_iff in Input; apply unsigned_nonnegative_signed_iff in Pins.
  rewrite InLength,address_value in Input by lia; rewrite PinLength,address_value in Pins by lia.
  repeat split; lia.
Qed.
Definition setup_fits_dec t d : {SetupFits t d}+{~SetupFits t d}.
Proof.
  unfold SetupFits,HeadFitsW.
  destruct (Z_le_dec (U (W (Z.of_nat (abiNeed t)))) (U (regs d R9))),
    (Z_le_dec 0 (S (regs d RSI))), (Z_le_dec 0 (S (regs d RCX))); try (right; tauto); left; tauto.
Qed.
Print Assumptions abi_fits_call.
End AguaLAbiCallBounds.
