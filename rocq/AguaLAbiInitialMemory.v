(** End-to-end representation of the pinned loader heap after its concrete
    table stores.  All array, descriptor, ROM, global and ownership fields of
    MemRel are derived from the incoming buffers and zero region. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores AguaLAbiDescriptorValues AguaLAbiDescriptorMemory
  AguaLAbiRomMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiBufferMemory AguaLAbiZeroWords AguaLAbiRegionMemory.
Import ListNotations X64Words X64 AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiGeometry AguaLAbiStores AguaLAbiDescriptorValues AguaLAbiDescriptorMemory
  AguaLAbiRomMemory AguaLAbiMemoryFrame AguaLAbiInitialHeap AguaLAbiBufferMemory AguaLAbiZeroWords AguaLAbiRegionMemory.
Set Implicit Arguments.
Module AguaLAbiInitialMemory.
Lemma nth_error_length {A} (xs:list A) i v : nth_error xs i=Some v -> (i<List.length xs)%nat.
Proof. intro At; apply nth_error_Some; rewrite At; discriminate. Qed.
Theorem abi_initial_memory t registers base size inputPointer pinPointer input pins m :
  abiTabOk t=true -> abiIO t=true ->
  AbiGeom t base size inputPointer (List.length input) pinPointer (List.length pins) ->
  SetupRegisters registers base inputPointer (List.length input) pinPointer (List.length pins) ->
  ZeroRegion m base size ->
  (forall i b,nth_error input i=Some b -> m (address (inputPointer+i))=Some b) ->
  (forall i b,nth_error pins i=Some b -> m (address (pinPointer+i))=Some b) ->
  MemRel (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins))
    (initialHeap t input pins) (initializedMemory registers t m).
Proof.
  intros Check IO Geometry Registers Zero Input Pins.
  pose proof (@setup_register_base registers base inputPointer (List.length input) pinPointer (List.length pins) Registers) as Base.
  pose proof (@initialized_descriptors t registers base inputPointer (List.length input) pinPointer (List.length pins) m Check Registers) as Descriptors.
  destruct (@abi_table_checked t Check) as [NB _]; constructor.
  - intros a Dom; apply initial_heap_byte_size; assumption.
  - intros a Dom; apply initial_heap_word_size; assumption.
  - intros a Dom i value At; destruct (@abi_byte_cases t a IO NB Dom) as [[-> Position]|[-> Position]].
    + rewrite initial_heap_bytes_input in At; cbn [abiLayout layoutTable arrayAddress]; rewrite Position.
      change (initializedMemory registers t m (address (inputPointer+i))=Some value).
      rewrite (@initialized_input_byte t registers base size inputPointer (List.length input) pinPointer (List.length pins) m i
        Check Geometry Base (@nth_error_length byte input i value At)); apply Input,At.
    + rewrite initial_heap_bytes_pins in At; cbn [abiLayout layoutTable arrayAddress]; rewrite Position.
      change (initializedMemory registers t m (address (pinPointer+i))=Some value).
      rewrite (@initialized_pin_byte t registers base size inputPointer (List.length input) pinPointer (List.length pins) m i
        Check Geometry Base (@nth_error_length byte pins i value At)); apply Pins,At.
  - intros a Dom i value At; change (nth_error (repeat (W 0) (abiSz t a)) i=Some value) in At.
    destruct (@repeat_at word value (W 0) (abiSz t a) i At) as [Index ->]; pose proof (@table_pos64_bounds t a Dom) as [Lower Upper].
    change (load 8 (initializedMemory registers t m)
      (address (arrayAddress (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) (pos64 t a)+8*i))=Some 0%Z).
    eapply initialized_word_zero; try eassumption; [lia|].
    rewrite abi_layout_word_size by lia; rewrite table_wAt_pos64 by exact Dom; exact Index.
  - exact (abi_descriptor_limit _ _ Descriptors).
  - exact (abi_descriptor_base _ _ Descriptors).
  - exact (abi_descriptor_length _ _ Descriptors).
  - intros p Lower Upper; apply (abi_descriptor_halves _ _ Descriptors p); auto.
  - intros i value At; eapply initialized_rom; eauto.
  - intros x Stack; eapply initialized_stack_owned; eauto.
  - intros x Result; eapply initialized_result_owned; eauto.
  - intros g Bound; change (load 8 (initializedMemory registers t m)
      (address (globalAddress (abiLayout t base inputPointer (List.length input) pinPointer (List.length pins)) g))=Some 0%Z).
    eapply initialized_global_zero; eauto.
Qed.
Print Assumptions abi_initial_memory.
End AguaLAbiInitialMemory.
