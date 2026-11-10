(** The actual immediate-store initializer writes every ROM byte at the
    physical table address required by MemRel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiDescriptorValues
  AguaLAbiValueIndices AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiRomValues.
Import ListNotations X64Words X64 X64Memory AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiStores AguaLAbiStoreMemory AguaLAbiStoreContents AguaLAbiDescriptorValues
  AguaLAbiValueIndices AguaLAbiValueBounds AguaLAbiDescriptorMemory AguaLAbiRomValues.
Set Implicit Arguments.
Module AguaLAbiRomMemory.
Lemma setup_cell_natural registers base off : registers R8=address base ->
  setupCell registers off=address (base+off).
Proof. exact (@setup_relative registers base off). Qed.
Theorem initialized_rom t registers base input inputLength pins pinLength m i value :
  abiTabOk t=true -> registers R8=address base -> nth_error (rom t) i=Some value ->
  initializedMemory registers t m (address (romStart (abiLayout t base input inputLength pins pinLength)+i))=Some value.
Proof.
  intros Check Base At.
  destruct (@rom_values_encoding (rom t) i value At) as [j [k [w [Word [K [Index Value]]]]]].
  assert (InValues:nth_error (abiVals t) (2+3*(nb t+nw t)+j)=Some (SetupImm w)) by (rewrite abi_rom_at; exact Word).
  pose proof (@setup_memory_byte registers 0 (abiVals t) m (2+3*(nb t+nw t)+j) (SetupImm w) k InValues K
    ltac:(pose proof (@abi_values_address_bound t Check); lia)) as Byte.
  cbn [setupValueOf] in Byte; rewrite Value in Byte.
  fold (initializedMemory registers t m) in Byte.
  rewrite (@setup_cell_natural registers base 0 Base),address_offset in Byte.
  replace (base+0+(8*(2+3*(nb t+nw t)+j)+k))%nat with
    (romStart (abiLayout t base input inputLength pins pinLength)+i)%nat in Byte.
  - exact Byte.
  - unfold romStart,abiLayout; cbn [tableAddress layoutTable]; lia.
Qed.
Print Assumptions initialized_rom.
End AguaLAbiRomMemory.
