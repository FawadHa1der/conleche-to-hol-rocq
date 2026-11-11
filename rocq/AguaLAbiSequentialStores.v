(** Exact ROM bytes and the write frame of the phase-B initialization.
    Consecutive descriptor/ROM stores preserve all mapped ownership and
    every byte outside their actual table interval. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiValueBounds
  AguaLAbiRomValues AguaLAbiRomMemory AguaLAbiSequential AguaLAbiSequentialIndices AguaLAbiSequentialDescriptors.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiValueBounds
  AguaLAbiRomValues AguaLAbiRomMemory AguaLAbiSequential AguaLAbiSequentialIndices AguaLAbiSequentialDescriptors.
Unset Implicit Arguments.
Module AguaLAbiSequentialStores.
Theorem seq_initialized_owned registers t out hdrf ctlf hw m q : Owned m q ->
  Owned (seqInitializedMemory registers t out hdrf ctlf hw m) q.
Proof. apply setup_stores_owned. Qed.
Theorem seq_initialized_outside t registers base out hdrf ctlf hw m x : registers R8=address base ->
  (Z.of_nat (base+8*List.length (seqVals t out hdrf ctlf hw))<wordModulus)%Z ->
  (Z.of_nat x<wordModulus)%Z -> (x<base \/ base+8*List.length (seqVals t out hdrf ctlf hw)<=x)%nat ->
  seqInitializedMemory registers t out hdrf ctlf hw m (address x)=m (address x).
Proof.
  intros Base End X Away; unfold seqInitializedMemory; apply setup_memory_outside; intros j J.
  rewrite (@setup_cell_natural registers base 0 Base),address_offset.
  intro Same; apply (f_equal U) in Same; rewrite !address_value in Same by lia; lia.
Qed.
Theorem seq_initialized_rom t registers base out hdrf ctlf hw m i value :
  abiTabOk t=true -> registers R8=address base -> nth_error (rom t) i=Some value ->
  seqInitializedMemory registers t out hdrf ctlf hw m (address (romStart (seqLayout t base out hdrf ctlf hw)+i))=Some value.
Proof.
  intros Check Base At.
  destruct (@rom_values_encoding (rom t) i value At) as [j [k [w [Word [K [Index Value]]]]]].
  assert (InValues:nth_error (seqVals t out hdrf ctlf hw) (2+3*(nb t+nw t)+j)=Some (SetupImm w))
    by (rewrite seq_rom_at; exact Word).
  pose proof (@setup_memory_byte registers 0 (seqVals t out hdrf ctlf hw) m (2+3*(nb t+nw t)+j) (SetupImm w) k InValues K
    ltac:(rewrite seq_values_length; pose proof (@abi_values_address_bound t Check); lia)) as Byte.
  cbn [setupValueOf] in Byte; rewrite Value in Byte.
  fold (seqInitializedMemory registers t out hdrf ctlf hw m) in Byte.
  rewrite (@setup_cell_natural registers base 0 Base),address_offset in Byte.
  replace (base+0+(8*(2+3*(nb t+nw t)+j)+k))%nat with
    (romStart (seqLayout t base out hdrf ctlf hw)+i)%nat in Byte.
  - exact Byte.
  - unfold romStart,seqLayout; cbn [tableAddress layoutTable]; lia.
Qed.
Print Assumptions seq_initialized_rom.
End AguaLAbiSequentialStores.
