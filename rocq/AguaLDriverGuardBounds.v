(** The driver need is representable for every ABI-checked table: abiNeed
    is a whole slot multiple, leaving enough room for its sixteen saved
    bytes below 2^64. The real unsigned branch exactly tests natural size. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiCall.
Import ListNotations X64Words X64 AguaLPhysicalLayout AguaLAbiLayout AguaLAbiGeometry AguaLAbiCall.
Unset Implicit Arguments.
Module AguaLDriverGuardBounds.
Local Opaque Nat.pow abiSlot.
Theorem driver_need_fit t : abiTabOk t=true -> (Z.of_nat (drvNeed t)<wordModulus)%Z.
Proof.
  intro Check; destruct (@abi_table_checked t Check) as [_ [_ [Bound _]]].
  apply Nat2Z.inj_lt in Bound; rewrite Nat2Z.inj_pow in Bound.
  unfold drvNeed,abiNeed in *; rewrite Nat2Z.inj_add,Nat2Z.inj_mul,abi_slot_value;
    rewrite Nat2Z.inj_mul,abi_slot_value in Bound.
  change (34359738368*Z.of_nat (nslot t)<18446744073709551616)%Z in Bound.
  change (34359738368*Z.of_nat (nslot t)+16<18446744073709551616)%Z; lia.
Qed.
Local Opaque abiNeed.
Theorem driver_need_unsigned t : abiTabOk t=true -> U (address (drvNeed t))=Z.of_nat (drvNeed t).
Proof. intro Check; apply address_value,driver_need_fit,Check. Qed.
Theorem driver_guard_bound t base size ip pp sp input pins target d :
  abiTabOk t=true -> AbiCall base size ip pp sp input pins target d ->
  Z.ltb (U (regs d R9)) (U (address (drvNeed t)))=Nat.ltb size (drvNeed t).
Proof.
  intros Check Call; rewrite (call_size Call),driver_need_unsigned by exact Check.
  rewrite address_value by (pose proof (call_region_fit Call); lia).
  destruct (Nat.ltb size (drvNeed t)) eqn:Bound.
  - apply Nat.ltb_lt in Bound; apply Z.ltb_lt; lia.
  - apply Nat.ltb_ge in Bound; apply Z.ltb_ge; lia.
Qed.
Print Assumptions driver_need_fit.
Print Assumptions driver_guard_bound.
End AguaLDriverGuardBounds.
