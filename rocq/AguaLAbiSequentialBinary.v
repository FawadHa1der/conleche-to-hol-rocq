(** Binary computation of the exact sequential initialization values. The
    equality to seqVals is proved before comparing the literal assembly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLAbiLayout AguaLAbiStores
  AguaLAbiBinaryValues AguaLAbiSequential.
Import ListNotations X64Words X64 AguaLTable AguaLAbiLayout AguaLAbiStores AguaLAbiBinaryValues AguaLAbiSequential.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLAbiSequentialBinary.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Definition seqBaseZ t out hdrf ctlf p := if (p<?nb t)%nat then BinaryImm (W 0) else
  if seqEmpty out ctlf (wAt t p) then BinaryImm (W 0) else
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then BinaryAddr ((2^35)*Z.of_nat (abiSlot64 t out))
  else BinaryAddr (abiOffsetZ t p).
Definition seqLengthZ t out hdrf ctlf hw p := if (p<?nb t)%nat then BinaryImm (W 0) else
  if seqEmpty out ctlf (wAt t p) then BinaryImm (W 0) else
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then BinaryImm (W (Z.of_nat hw))
  else BinaryImm (W (abiSizeZ t (wAt t p))).
Definition seqHalvesZ t out hdrf ctlf hw p := if (p<?nb t)%nat then BinaryImm (W 0) else
  if seqEmpty out ctlf (wAt t p) then BinaryImm (W 0) else
  if AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf) then BinaryImm (W (2*Z.of_nat hw))
  else BinaryImm (W (2*abiSizeZ t (wAt t p))).
Definition seqValuesZ t out hdrf ctlf hw := [BinaryAddr (2^35+2^30);BinaryAddr (2^35)]++
  map (seqBaseZ t out hdrf ctlf) (seq 0 (nb t+nw t))++
  map (seqLengthZ t out hdrf ctlf hw) (seq 0 (nb t+nw t))++
  map (seqHalvesZ t out hdrf ctlf hw) (seq 0 (nb t+nw t))++map liftSetup (romVals (rom t)).
Lemma seq_base_binary t out hdrf ctlf p : seqBaseZ t out hdrf ctlf p=liftSetup (seqBase t out hdrf ctlf p).
Proof.
  unfold seqBaseZ,seqBase; destruct (p<?nb t)%nat; [reflexivity|].
  destruct (seqEmpty out ctlf (wAt t p)); [reflexivity|].
  destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); cbn [liftSetup].
  - rewrite Nat2Z.inj_mul,abi_slot_value; reflexivity.
  - rewrite abi_offset_binary; reflexivity.
Qed.
Lemma seq_length_binary t out hdrf ctlf hw p : seqLengthZ t out hdrf ctlf hw p=liftSetup (seqLen t out hdrf ctlf hw p).
Proof.
  unfold seqLengthZ,seqLen; destruct (p<?nb t)%nat; [reflexivity|].
  destruct (seqEmpty out ctlf (wAt t p)); [reflexivity|].
  destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); cbn [liftSetup]; [reflexivity|rewrite abi_size_binary; reflexivity].
Qed.
Lemma seq_halves_binary t out hdrf ctlf hw p : seqHalvesZ t out hdrf ctlf hw p=liftSetup (seqLen32 t out hdrf ctlf hw p).
Proof.
  unfold seqHalvesZ,seqLen32; destruct (p<?nb t)%nat; [reflexivity|].
  destruct (seqEmpty out ctlf (wAt t p)); [reflexivity|].
  destruct (AguaL.tierEq (wAt t p) (AguaL.tier0 hdrf)); cbn [liftSetup].
  - rewrite Nat2Z.inj_mul; reflexivity.
  - rewrite abi_size_binary,Nat2Z.inj_mul; reflexivity.
Qed.
Theorem seq_values_binary t out hdrf ctlf hw : seqValuesZ t out hdrf ctlf hw=map liftSetup (seqVals t out hdrf ctlf hw).
Proof.
  unfold seqValuesZ,seqVals; rewrite !map_app,!map_map; cbn [map liftSetup].
  rewrite Nat2Z.inj_add,abi_slot_value,abi_stack_value; f_equal.
  apply f_equal2; [apply map_ext; intro p; apply seq_base_binary|].
  apply f_equal2; [apply map_ext; intro p; apply seq_length_binary|].
  apply f_equal2; [apply map_ext; intro p; apply seq_halves_binary|reflexivity].
Qed.
Print Assumptions seq_values_binary.
End AguaLAbiSequentialBinary.
