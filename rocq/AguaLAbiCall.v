(** Incoming System V call facts from pinned Final/Abi.lean: two buffers,
    mapped zero region and the caller's disjoint 32-byte stack window. These
    are physical inputs, with no checker or compiler-correctness premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64MemoryOwnership AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiHead AguaLAbiWordLimits AguaLAbiDescriptorValues AguaLAbiMemoryFrame.
Import ListNotations X64Words X64 X64MemoryOwnership AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiHead AguaLAbiWordLimits AguaLAbiDescriptorValues AguaLAbiMemoryFrame.
Set Implicit Arguments.
Module AguaLAbiCall.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Record AbiCall base size inputPointer pinPointer sp input pins target d : Prop := {
  call_registers : SetupRegisters (regs d) base inputPointer (List.length input) pinPointer (List.length pins);
  call_size : regs d R9=address size;
  call_stack : regs d RSP=address sp;
  call_input : forall i b,nth_error input i=Some b -> dmem d (address (inputPointer+i))=Some b;
  call_pins : forall i b,nth_error pins i=Some b -> dmem d (address (pinPointer+i))=Some b;
  call_zero : ZeroRegion (dmem d) base size;
  call_region_fit : (Z.of_nat (base+size)<wordModulus)%Z;
  call_input_fit : (Z.of_nat (inputPointer+List.length input)<wordModulus)%Z;
  call_pin_fit : (Z.of_nat (pinPointer+List.length pins)<wordModulus)%Z;
  call_input_region : forall x,(inputPointer<=x<inputPointer+List.length input)%nat -> (x<base \/ base+size<=x)%nat;
  call_pin_region : forall x,(pinPointer<=x<pinPointer+List.length pins)%nat -> (x<base \/ base+size<=x)%nat;
  call_buffers : forall x,(inputPointer<=x<inputPointer+List.length input)%nat -> ~(pinPointer<=x<pinPointer+List.length pins)%nat;
  call_return : load 8 (dmem d) (address sp)=Some (U target);
  call_caller : forall x,(sp-24<=x<sp+8)%nat -> Owned (dmem d) (address x) /\
    (x<base \/ base+size<=x)%nat /\ ~(inputPointer<=x<inputPointer+List.length input)%nat /\
    ~(pinPointer<=x<pinPointer+List.length pins)%nat;
  call_stack_room : (24<=sp)%nat;
  call_stack_fit : (Z.of_nat (sp+8)<wordModulus)%Z
}.
Unset Implicit Arguments.
Theorem abi_call_geometry t base size inputPointer pinPointer sp input pins target d :
  AbiCall base size inputPointer pinPointer sp input pins target d -> (abiNeed t<=size)%nat ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins).
Proof.
  intros Call Need; destruct Call; constructor; assumption.
Qed.
Theorem abi_call_fits t base size inputPointer pinPointer sp input pins target d :
  abiTabOk t=true -> AbiCall base size inputPointer pinPointer sp input pins target d ->
  (abiNeed t<=size)%nat -> (Z.of_nat (List.length input)<halfModulus)%Z ->
  (Z.of_nat (List.length pins)<halfModulus)%Z -> SetupFits t d.
Proof.
  intros Check Call Need Input Pins; unfold SetupFits,HeadFitsW.
  pose proof (call_region_fit Call) as Region.
  destruct (call_registers Call) as [Base In InLength Pin PinLength].
  split.
  - rewrite abi_need_unsigned by exact Check; rewrite (call_size Call),address_value by lia; lia.
  - split; apply unsigned_nonnegative_signed_iff.
    + rewrite InLength,address_value; [exact Input|unfold halfModulus,wordModulus in *; lia].
    + rewrite PinLength,address_value; [exact Pins|unfold halfModulus,wordModulus in *; lia].
Qed.
Print Assumptions abi_call_fits.
End AguaLAbiCall.
