(** The literal phase-B initializer values denote its concrete physical
    bases and lengths. Only the actual region base register is required. *)
From Stdlib Require Import Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLPhysicalLayout
  AguaLAbiLayout AguaLAbiStores AguaLAbiDescriptorValues AguaLAbiSequential.
Import X64Words X64 AguaLTable AguaLPhysicalLayout AguaLAbiLayout AguaLAbiStores
  AguaLAbiDescriptorValues AguaLAbiSequential.
Unset Implicit Arguments.
Module AguaLAbiSequentialValues.
Local Opaque abiSlot abiStack abiWords Nat.pow.
Theorem seq_base_value t registers base out hdrf ctlf hw p : registers R8=address base ->
  setupValueOf registers (seqBase t out hdrf ctlf p)=address (arrayAddress (seqLayout t base out hdrf ctlf hw) p).
Proof.
  intro Base; unfold seqBase; cbn [seqLayout arrayAddress].
  destruct (p<?nb t)%nat; [reflexivity|].
  destruct (seqEmpty out ctlf (wAt t p)); [reflexivity|].
  destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); apply setup_relative,Base.
Qed.
Theorem seq_length_value t registers base out hdrf ctlf hw p :
  setupValueOf registers (seqLen t out hdrf ctlf hw p)=address (arraySize (seqLayout t base out hdrf ctlf hw) p).
Proof.
  unfold seqLen; cbn [seqLayout arraySize].
  destruct (p<?nb t)%nat, (seqEmpty out ctlf (wAt t p)), (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); reflexivity.
Qed.
Theorem seq_halves_value t registers base out hdrf ctlf hw p :
  setupValueOf registers (seqLen32 t out hdrf ctlf hw p)=address (2*arraySize (seqLayout t base out hdrf ctlf hw) p).
Proof.
  unfold seqLen32; cbn [seqLayout arraySize].
  destruct (p<?nb t)%nat, (seqEmpty out ctlf (wAt t p)), (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); reflexivity.
Qed.
Print Assumptions seq_base_value.
End AguaLAbiSequentialValues.
