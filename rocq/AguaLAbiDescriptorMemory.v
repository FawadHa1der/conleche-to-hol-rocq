(** The initialized concrete byte memory contains every required descriptor,
    with the table's exact offsets rather than an assumed representation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents
  AguaLAbiDescriptorValues AguaLAbiValueIndices AguaLAbiValueBounds.
Import ListNotations X64Words X64 AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents
  AguaLAbiDescriptorValues AguaLAbiValueIndices AguaLAbiValueBounds.
Unset Implicit Arguments.
Module AguaLAbiDescriptorMemory.
Local Opaque Nat.pow abiSlot abiStack abiWords.
Definition initializedMemory registers t m := setupMemory registers 0 (abiVals t) m.
Record AbiDescriptors G m : Prop := {
  abi_descriptor_top : load 8 m (tableCell G 0)=Some (U (address (stackHigh G)));
  abi_descriptor_limit : load 8 m (tableCell G 8)=Some (U (address (stackLow G)));
  abi_descriptor_base : forall p,(p<nb (layoutTable G)+nw (layoutTable G))%nat ->
    load 8 m (tableCell G (dbase (layoutTable G) p))=Some (U (address (arrayAddress G p)));
  abi_descriptor_length : forall p,(p<nb (layoutTable G)+nw (layoutTable G))%nat ->
    load 8 m (tableCell G (dlen (layoutTable G) p))=Some (U (address (arraySize G p)));
  abi_descriptor_halves : forall p,(nb (layoutTable G)<=p<nb (layoutTable G)+nw (layoutTable G))%nat ->
    load 8 m (tableCell G (dlen32 (layoutTable G) p))=Some (U (address (2*arraySize G p)))
}.
Lemma setup_table_load t registers base input inputLength pins pinLength m i v :
  abiTabOk t=true -> registers R8=address base -> nth_error (abiVals t) i=Some v ->
  load 8 (initializedMemory registers t m)
    (tableCell (abiLayout t base input inputLength pins pinLength) (8*Z.of_nat i))=
    Some (U (setupValueOf registers v)).
Proof.
  intros Check Base At; unfold initializedMemory.
  replace (tableCell (abiLayout t base input inputLength pins pinLength) (8*Z.of_nat i))
    with (setupCell registers (0+8*i)).
  - apply setup_memory_load; [exact At|pose proof (@abi_values_address_bound t Check); lia].
  - unfold tableCell,abiLayout,setupCell; cbn [tableAddress]; rewrite Base; unfold address.
    rewrite U_W,W_add_mod; rewrite Nat2Z.inj_add,Nat2Z.inj_mul; reflexivity.
Qed.
Theorem initialized_descriptors t registers base input inputLength pins pinLength m :
  abiTabOk t=true -> SetupRegisters registers base input inputLength pins pinLength ->
  AbiDescriptors (abiLayout t base input inputLength pins pinLength) (initializedMemory registers t m).
Proof.
  intros Check Registers; pose proof (setup_register_base _ _ _ _ _ _ Registers) as Base.
  destruct (@abi_table_checked t Check) as [NB _]; constructor.
  - pose proof (@setup_table_load t registers base input inputLength pins pinLength m 0
      (SetupAddr (abiSlot+abiStack)) Check Base (abi_stack_high_at t)) as Load.
    rewrite (@setup_relative registers base (abiSlot+abiStack) Base) in Load.
    cbn [abiLayout stackHigh]; replace (base+abiSlot+abiStack)%nat with (base+(abiSlot+abiStack))%nat by lia; exact Load.
  - pose proof (@setup_table_load t registers base input inputLength pins pinLength m 1
      (SetupAddr abiSlot) Check Base (abi_stack_low_at t)) as Load.
    rewrite (@setup_relative registers base abiSlot Base) in Load; exact Load.
  - intros p Bound; pose proof (@setup_table_load t registers base input inputLength pins pinLength m (2+p)
      (abiBase t p) Check Base (@abi_base_at t p Bound)) as Load.
    rewrite (@setup_base_value t registers base input inputLength pins pinLength p NB Registers) in Load.
    unfold dbase; cbn [abiLayout layoutTable] in *.
    replace (16+8*Z.of_nat p)%Z with (8*Z.of_nat (2+p))%Z by (rewrite Nat2Z.inj_add; lia); exact Load.
  - intros p Bound; pose proof (@setup_table_load t registers base input inputLength pins pinLength m (2+(nb t+nw t)+p)
      (abiLen t p) Check Base (@abi_length_at t p Bound)) as Load.
    rewrite (@setup_length_value t registers base input inputLength pins pinLength p NB Registers) in Load.
    unfold dlen; cbn [abiLayout layoutTable] in *.
    replace (16+8*Z.of_nat (nb t+nw t)+8*Z.of_nat p)%Z with (8*Z.of_nat (2+(nb t+nw t)+p))%Z
      by (rewrite !Nat2Z.inj_add; lia); exact Load.
  - intros p [Lower Bound]; pose proof (@setup_table_load t registers base input inputLength pins pinLength m (2+2*(nb t+nw t)+p)
      (abiLen32 t p) Check Base (@abi_halves_at t p Bound)) as Load.
    rewrite (@setup_halves_value t registers base input inputLength pins pinLength p NB ltac:(cbn [abiLayout layoutTable] in Lower; lia)) in Load.
    unfold dlen32; cbn [abiLayout layoutTable] in *.
    replace (16+16*Z.of_nat (nb t+nw t)+8*Z.of_nat p)%Z with (8*Z.of_nat (2+2*(nb t+nw t)+p))%Z
      by (rewrite !Nat2Z.inj_add,Nat2Z.inj_mul; lia); exact Load.
Qed.
Print Assumptions initialized_descriptors.
End AguaLAbiDescriptorMemory.
