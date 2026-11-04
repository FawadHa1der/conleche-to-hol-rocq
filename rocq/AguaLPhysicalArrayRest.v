(** Physical array separation supplies every other-object safety premise of
    the checked byte/word/packed store and copy update lemmas. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 AguaL AguaLCompileContext AguaLHeapView AguaLTable AguaLTableFacts
  AguaLTableByteUpdate AguaLTableWordUpdate AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalArrayRegions AguaLPhysicalArraySafety.
Import X64Words X64 AguaLCompileContext AguaLHeapView AguaLTable AguaLTableFacts
  AguaLTableByteUpdate AguaLTableWordUpdate AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState
  AguaLPhysicalArrayRegions AguaLPhysicalArraySafety.
Set Implicit Arguments.
Module AguaLPhysicalArrayRest.
Lemma distinct_byte_positions t a b : dom8 t a=true -> dom8 t b=true -> a<>b -> pos8 t a<>pos8 t b.
Proof.
  intros A B Other Eq; pose proof (@table_wAt_pos8 t a A) as At; rewrite Eq,(@table_wAt_pos8 t b B) in At.
  apply Other; unfold AguaL.tier0 in At; congruence.
Qed.
Lemma distinct_word_positions t a b : dom64 t a=true -> dom64 t b=true -> a<>b -> pos64 t a<>pos64 t b.
Proof.
  intros A B Other Eq; pose proof (@table_wAt_pos64 t a A) as At; rewrite Eq,(@table_wAt_pos64 t b B) in At; congruence.
Qed.
Theorem physical_byte_rest G c l d a A : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  dom8 (layoutTable G) a=true -> ArrayAddresses G (pos8 (layoutTable G) a) A ->
  ByteRestSafe c (layoutTable G) (layoutWorld G) l d a A.
Proof.
  intros L M T R Dom Arr; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P; constructor.
  - intros b B Other; eapply physical_array_byte_safe with (p:=pos8 (layoutTable G) a); [exact L|exact M|exact T|exact R|lia|exact Arr|exact B|].
    eapply distinct_byte_positions; [exact Dom|exact B|congruence].
  - intros b B; pose proof (@table_pos64_bounds (layoutTable G) b B) as [Lo Hi].
    eapply physical_array_word_safe with (p:=pos8 (layoutTable G) a); [exact L|exact M|exact T|exact R|lia|exact Arr|exact B|lia].
  - intros g B; eapply physical_array_global_safe with (p:=pos8 (layoutTable G) a); [exact L|lia|exact Arr|exact R|exact B].
  - eapply physical_array_rom_safe with (p:=pos8 (layoutTable G) a); [exact L|lia|exact Arr|exact R].
Qed.
Theorem physical_word_rest G c l d a A : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  dom64 (layoutTable G) a=true -> ArrayAddresses G (pos64 (layoutTable G) a) A ->
  WordRestSafe c (layoutTable G) (layoutWorld G) l d a A.
Proof.
  intros L M T R Dom Arr; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo P]; constructor.
  - intros b B; pose proof (@table_pos8_bounds (layoutTable G) b B) as Hi.
    eapply physical_array_byte_safe with (p:=pos64 (layoutTable G) a); [exact L|exact M|exact T|exact R|exact P|exact Arr|exact B|lia].
  - intros b B Other; eapply physical_array_word_safe with (p:=pos64 (layoutTable G) a); [exact L|exact M|exact T|exact R|exact P|exact Arr|exact B|].
    eapply distinct_word_positions; [exact Dom|exact B|congruence].
  - intros g B; eapply physical_array_global_safe with (p:=pos64 (layoutTable G) a); [exact L|exact P|exact Arr|exact R|exact B].
  - eapply physical_array_rom_safe with (p:=pos64 (layoutTable G) a); [exact L|exact P|exact Arr|exact R].
Qed.
Print Assumptions physical_byte_rest.
Print Assumptions physical_word_rest.
End AguaLPhysicalArrayRest.
