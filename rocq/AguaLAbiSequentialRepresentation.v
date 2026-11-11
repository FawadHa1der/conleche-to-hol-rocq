(** Full source/byte-memory representation after the actual phase-B table
    stores. The original arbitrary source heap supplies word data; the
    emitted stores establish descriptors/ROM and preserve data and globals. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiDescriptorMemory AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialMemory
  AguaLAbiSequentialHeapShape AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialReads.
Import ListNotations X64Words X64 AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiDescriptorMemory AguaLAbiSequential AguaLAbiSequentialFacts AguaLAbiSequentialMemory
  AguaLAbiSequentialHeapShape AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialReads.
Unset Implicit Arguments.
Module AguaLAbiSequentialRepresentation.
Theorem seq_initialized_memory t registers base size input n pins np out hdrf ctlf hw m raw :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> (abiNeed t<=size)%nat -> (Z.of_nat (base+size)<wordModulus)%Z ->
  registers R8=address base -> MemRel (abiLayout t base input n pins np) m raw ->
  MemRel (seqLayout t base out hdrf ctlf hw) (seqMem0 m out hdrf ctlf hw)
    (seqInitializedMemory registers t out hdrf ctlf hw raw).
Proof.
  intros Check Params Need Fit Base Memory.
  pose proof (seq_initialized_descriptors t registers base out hdrf ctlf hw raw Check Base) as Descriptors.
  constructor.
  - intros a Dom; rewrite seq_memory_bytes; cbn [List.length].
    symmetry; apply seq_byte_size; eapply table_pos8_bounds,Dom.
  - intros a Dom; eapply seq_word_length; eassumption.
  - intros a Dom i value At; rewrite seq_memory_bytes in At; destruct i; discriminate.
  - intros a Dom i value At; eapply seq_initializer_word_read; eassumption.
  - exact (abi_descriptor_limit _ _ Descriptors).
  - exact (abi_descriptor_base _ _ Descriptors).
  - exact (abi_descriptor_length _ _ Descriptors).
  - intros p Low High; apply (abi_descriptor_halves _ _ Descriptors); split; assumption.
  - intros i value At; eapply seq_initialized_rom; eassumption.
  - intros x At; apply seq_initialized_owned; apply (mem_stack Memory); exact At.
  - intros x At; apply seq_initialized_owned; apply (mem_result Memory); exact At.
  - intros g Gg.
    change (load 8 (seqInitializedMemory registers t out hdrf ctlf hw raw)
      (address (globalAddress (abiLayout t base input n pins np) g))=Some (U (AguaL.globals m g))).
    rewrite (seq_initializer_global_load t registers base size input n pins np out hdrf ctlf hw raw g Check Need Fit Base Gg).
    apply (mem_global Memory),Gg.
Qed.
Print Assumptions seq_initialized_memory.
End AguaLAbiSequentialRepresentation.
