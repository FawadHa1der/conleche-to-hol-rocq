(** The real phase-B stores establish every stack/base/length descriptor,
    with the exact byte offsets used by the compiled checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiDescriptorValues
  AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiSequential AguaLAbiSequentialIndices AguaLAbiSequentialValues.
Import ListNotations X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiDescriptorValues
  AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiSequential AguaLAbiSequentialIndices AguaLAbiSequentialValues.
Unset Implicit Arguments.
Module AguaLAbiSequentialDescriptors.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Definition seqInitializedMemory registers t out hdrf ctlf hw m := setupMemory registers 0 (seqVals t out hdrf ctlf hw) m.
Lemma seq_table_load t registers base out hdrf ctlf hw m i v :
  abiTabOk t=true -> registers R8=address base -> nth_error (seqVals t out hdrf ctlf hw) i=Some v ->
  load 8 (seqInitializedMemory registers t out hdrf ctlf hw m)
    (tableCell (seqLayout t base out hdrf ctlf hw) (8*Z.of_nat i))=Some (U (setupValueOf registers v)).
Proof.
  intros Check Base At; unfold seqInitializedMemory.
  replace (tableCell (seqLayout t base out hdrf ctlf hw) (8*Z.of_nat i)) with (setupCell registers (0+8*i)).
  - apply setup_memory_load; [exact At|rewrite seq_values_length; pose proof (@abi_values_address_bound t Check); lia].
  - unfold tableCell,seqLayout,setupCell; cbn [tableAddress]; rewrite Base; unfold address.
    rewrite U_W,W_add_mod; rewrite Nat2Z.inj_add,Nat2Z.inj_mul; reflexivity.
Qed.
Theorem seq_initialized_descriptors t registers base out hdrf ctlf hw m :
  abiTabOk t=true -> registers R8=address base ->
  AbiDescriptors (seqLayout t base out hdrf ctlf hw) (seqInitializedMemory registers t out hdrf ctlf hw m).
Proof.
  intros Check Base; constructor.
  - pose proof (seq_table_load t registers base out hdrf ctlf hw m 0 (SetupAddr (abiSlot+abiStack))
      Check Base (seq_stack_high_at t out hdrf ctlf hw)) as Load.
    rewrite (@setup_relative registers base (abiSlot+abiStack) Base) in Load.
    cbn [seqLayout stackHigh]; replace (base+abiSlot+abiStack)%nat with (base+(abiSlot+abiStack))%nat by lia; exact Load.
  - pose proof (seq_table_load t registers base out hdrf ctlf hw m 1 (SetupAddr abiSlot)
      Check Base (seq_stack_low_at t out hdrf ctlf hw)) as Load.
    rewrite (@setup_relative registers base abiSlot Base) in Load; exact Load.
  - intros p Bound; pose proof (seq_table_load t registers base out hdrf ctlf hw m (2+p)
      (seqBase t out hdrf ctlf p) Check Base (seq_base_at t out hdrf ctlf hw p Bound)) as Load.
    rewrite (seq_base_value t registers base out hdrf ctlf hw p Base) in Load.
    unfold dbase; cbn [seqLayout layoutTable] in *.
    replace (16+8*Z.of_nat p)%Z with (8*Z.of_nat (2+p))%Z by (rewrite Nat2Z.inj_add; lia); exact Load.
  - intros p Bound; pose proof (seq_table_load t registers base out hdrf ctlf hw m (2+(nb t+nw t)+p)
      (seqLen t out hdrf ctlf hw p) Check Base (seq_length_at t out hdrf ctlf hw p Bound)) as Load.
    rewrite (seq_length_value t registers base out hdrf ctlf hw p) in Load.
    unfold dlen; cbn [seqLayout layoutTable] in *.
    replace (16+8*Z.of_nat (nb t+nw t)+8*Z.of_nat p)%Z with (8*Z.of_nat (2+(nb t+nw t)+p))%Z
      by (rewrite !Nat2Z.inj_add; lia); exact Load.
  - intros p [Lower Bound]; pose proof (seq_table_load t registers base out hdrf ctlf hw m (2+2*(nb t+nw t)+p)
      (seqLen32 t out hdrf ctlf hw p) Check Base (seq_halves_at t out hdrf ctlf hw p Bound)) as Load.
    rewrite (seq_halves_value t registers base out hdrf ctlf hw p) in Load.
    unfold dlen32; cbn [seqLayout layoutTable] in *.
    replace (16+16*Z.of_nat (nb t+nw t)+8*Z.of_nat p)%Z with (8*Z.of_nat (2+2*(nb t+nw t)+p))%Z
      by (rewrite !Nat2Z.inj_add,Nat2Z.inj_mul; lia); exact Load.
Qed.
Print Assumptions seq_initialized_descriptors.
End AguaLAbiSequentialDescriptors.
