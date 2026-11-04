(** All byte/word/tier/packed shared write-safety contracts follow from the
    upstream physical layout and exact slot condition. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames AguaL AguaLCompileContext AguaLHeapView AguaLStoreSuffix
  AguaLTable AguaLTableFacts AguaLByteCommand AguaLWordCommand AguaLTierWordCommand AguaLPackedCommand
  AguaLCompiledByteState AguaLCompiledWordState AguaLCompiledTierState AguaLCompiledPackedState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalArrayRegions AguaLPhysicalArraySafety AguaLPhysicalArrayRest AguaLPhysicalArrayLocals AguaLPhysicalStoreRegions.
Import X64Words X64 X64Frames AguaLCompileContext AguaLHeapView AguaLStoreSuffix
  AguaLTable AguaLTableFacts AguaLByteCommand AguaLWordCommand AguaLTierWordCommand AguaLPackedCommand
  AguaLCompiledByteState AguaLCompiledWordState AguaLCompiledTierState AguaLCompiledPackedState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalFrame AguaLTemporaryFit
  AguaLPhysicalArrayRegions AguaLPhysicalArraySafety AguaLPhysicalArrayRest AguaLPhysicalArrayLocals AguaLPhysicalStoreRegions.
Set Implicit Arguments.
Module AguaLPhysicalArrayWrites.
Theorem physical_byte_write_safe G c l d F a j : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F -> SlotFit c F ->
  dom8 (layoutTable G) a=true -> (U j<Z.of_nat (List.length (AguaL.bytes (AguaL.heap l) a)))%Z ->
  ByteWriteSafe c (layoutTable G) (layoutWorld G) l d a j.
Proof.
  intros L M T R Bounds Slots Dom J; pose proof (@physical_byte_store_addresses G (AguaL.heap l) d a j L M Dom J) as Arr.
  pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P; split; [|split].
  - eapply array_byte_descriptors with (p:=pos8 (layoutTable G) a); [exact L|lia|exact Arr|exact T|exact R|exact Dom].
  - eapply physical_byte_rest; eauto.
  - eapply physical_array_locals_safe with (p:=pos8 (layoutTable G) a); [exact L|exact Bounds|exact Slots|lia|exact Arr].
Qed.
Theorem physical_word_write_safe G c l d F a j : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F -> SlotFit c F ->
  dom64 (layoutTable G) (AguaL.tier0 a)=true -> (U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a))))%Z ->
  WordWriteSafe c (layoutTable G) (layoutWorld G) l d a j.
Proof.
  intros L M T R Bounds Slots Dom J; pose proof (@physical_word_store_addresses G (AguaL.heap l) d (AguaL.tier0 a) j L M Dom J) as Arr.
  pose proof (@table_pos64_bounds (layoutTable G) (AguaL.tier0 a) Dom) as [Lo P]; split; [|split].
  - eapply array_word_descriptors; [exact L|exact P|exact Arr|exact T|exact R|exact Dom].
  - eapply physical_word_rest; eauto.
  - eapply physical_array_locals_safe; [exact L|exact Bounds|exact Slots|exact P|exact Arr].
Qed.
Theorem physical_tier_write_safe G c l d F a value j : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F -> SlotFit c F ->
  dom64 (layoutTable G) (AguaL.tierA a value)=true -> (U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value))))%Z ->
  TierWriteSafe c (layoutTable G) (layoutWorld G) l d a value j.
Proof.
  intros L M T R Bounds Slots Dom J; pose proof (@physical_word_store_addresses G (AguaL.heap l) d (AguaL.tierA a value) j L M Dom J) as Arr.
  pose proof (@table_pos64_bounds (layoutTable G) (AguaL.tierA a value) Dom) as [Lo P]; split; [|split].
  - eapply array_word_descriptors; [exact L|exact P|exact Arr|exact T|exact R|exact Dom].
  - eapply physical_word_rest; eauto.
  - eapply physical_array_locals_safe; [exact L|exact Bounds|exact Slots|exact P|exact Arr].
Qed.
Theorem physical_packed_write_safe G c l d F a value j : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F -> SlotFit c F ->
  dom64 (layoutTable G) (AguaL.tierA a value)=true -> (U j<2*Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tierA a value))))%Z ->
  PackedWriteSafe c (layoutTable G) (layoutWorld G) l d a value j.
Proof.
  intros L M T R Bounds Slots Dom J; pose proof (@physical_packed_store_addresses G (AguaL.heap l) d (AguaL.tierA a value) j L M Dom J) as Arr.
  pose proof (@table_pos64_bounds (layoutTable G) (AguaL.tierA a value) Dom) as [Lo P]; split; [|split].
  - eapply array_word_descriptors; [exact L|exact P|exact Arr|exact T|exact R|exact Dom].
  - eapply physical_word_rest; eauto.
  - eapply physical_array_locals_safe; [exact L|exact Bounds|exact Slots|exact P|exact Arr].
Qed.
Print Assumptions physical_byte_write_safe.
Print Assumptions physical_word_write_safe.
Print Assumptions physical_tier_write_safe.
Print Assumptions physical_packed_write_safe.
End AguaLPhysicalArrayWrites.
