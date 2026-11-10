(** Binary evaluation of exact ABI setup values. The large slot lengths and
    offsets stay binary during computation; equalities below justify every
    conversion back to the natural-coordinate specification. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLTable AguaLAbiLayout AguaLAbiStores.
Import ListNotations X64Words X64 AguaLTable AguaLAbiLayout AguaLAbiStores.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLAbiBinaryValues.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Inductive binarySetup := BinaryReg (r:reg) | BinaryImm (w:word) | BinaryAddr (off:Z).
Definition liftSetup v := match v with SetupReg r=>BinaryReg r|SetupImm w=>BinaryImm w|SetupAddr off=>BinaryAddr (Z.of_nat off) end.
Definition abiSizeZ t a := match tbl64 t a with Some _=>Z.of_nat (min64 t a)|None=>2^32 end.
Definition abiOffsetZ t p := match tbl64 t (wAt t p) with Some c=>Z.of_nat c|None=>(2^35)*Z.of_nat (slotOf t p) end.
Definition abiBaseZ t p := if (p<?nbuf t)%nat then if Nat.eqb p 0 then BinaryReg RDI else BinaryReg RDX
  else if (p<?nb t)%nat then BinaryAddr ((2^35)*Z.of_nat (slotOf t p)) else BinaryAddr (abiOffsetZ t p).
Definition abiLengthZ t p := if (p<?nbuf t)%nat then if Nat.eqb p 0 then BinaryReg RSI else BinaryReg RCX
  else if (p<?nb t)%nat then BinaryImm (W (2^35)) else BinaryImm (W (abiSizeZ t (wAt t p))).
Definition abiHalvesZ t p := if (p<?nb t)%nat then BinaryImm (W 0) else BinaryImm (W (2*abiSizeZ t (wAt t p))).
Definition abiValuesZ t := [BinaryAddr (2^35+2^30);BinaryAddr (2^35)]++
  map (abiBaseZ t) (seq 0 (nb t+nw t))++map (abiLengthZ t) (seq 0 (nb t+nw t))++
  map (abiHalvesZ t) (seq 0 (nb t+nw t))++map liftSetup (romVals (rom t)).
Lemma abi_size_binary t a : abiSizeZ t a=Z.of_nat (abiSz t a).
Proof. unfold abiSizeZ,abiSz; destruct (tbl64 t a); [reflexivity|rewrite abi_words_value; reflexivity]. Qed.
Lemma abi_offset_binary t p : abiOffsetZ t p=Z.of_nat (abiOff t p).
Proof. unfold abiOffsetZ,abiOff; destruct (tbl64 t (wAt t p)); [reflexivity|rewrite Nat2Z.inj_mul,abi_slot_value; reflexivity]. Qed.
Lemma abi_base_binary t p : abiBaseZ t p=liftSetup (abiBase t p).
Proof.
  unfold abiBaseZ,abiBase; destruct (p<?nbuf t)%nat; [destruct (Nat.eqb p 0); reflexivity|].
  destruct (p<?nb t)%nat; cbn [liftSetup]; [rewrite Nat2Z.inj_mul,abi_slot_value; reflexivity|rewrite abi_offset_binary; reflexivity].
Qed.
Lemma abi_length_binary t p : abiLengthZ t p=liftSetup (abiLen t p).
Proof.
  unfold abiLengthZ,abiLen; destruct (p<?nbuf t)%nat; [destruct (Nat.eqb p 0); reflexivity|].
  destruct (p<?nb t)%nat; cbn [liftSetup]; [rewrite abi_slot_value; reflexivity|rewrite abi_size_binary; reflexivity].
Qed.
Lemma abi_halves_binary t p : abiHalvesZ t p=liftSetup (abiLen32 t p).
Proof. unfold abiHalvesZ,abiLen32; destruct (p<?nb t)%nat; [reflexivity|cbn [liftSetup]; rewrite abi_size_binary,Nat2Z.inj_mul; reflexivity]. Qed.
Theorem abi_values_binary t : abiValuesZ t=map liftSetup (abiVals t).
Proof.
  unfold abiValuesZ,abiVals; rewrite !map_app,!map_map; cbn [map liftSetup].
  rewrite Nat2Z.inj_add,abi_slot_value,abi_stack_value; f_equal.
  apply f_equal2; [apply map_ext; intro p; apply abi_base_binary|].
  apply f_equal2; [apply map_ext; intro p; apply abi_length_binary|].
  apply f_equal2; [apply map_ext; intro p; apply abi_halves_binary|reflexivity].
Qed.
Print Assumptions abi_values_binary.
End AguaLAbiBinaryValues.
