(** Derive descriptor and other-array safety from the actual physical layout,
    for any footprint contained in one declared array. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalArrayRegions.
Import X64Words X64 X64Memory X64MemoryFrames AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalArrayRegions.
Set Implicit Arguments.
Module AguaLPhysicalArraySafety.
Lemma array_table_word_safe G p A x : LayoutOk G -> (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  ArrayAddresses G p A -> (forall i,(i<8)%nat -> InTable G (x+i)) -> wordSafe A (address x).
Proof. intros L P Arr Table i I; rewrite address_offset; eapply array_addresses_table_safe; [exact L|exact P|exact Arr|apply Table,I]. Qed.
Lemma array_byte_descriptors G c d p A a : LayoutOk G -> (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  ArrayAddresses G p A -> tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  dom8 (layoutTable G) a=true ->
  wordSafe A (descriptor d (tByteLength (tab c) a)) /\ wordSafe A (descriptor d (tByteBase (tab c) a)).
Proof.
  intros L P Arr T R Dom; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as B.
  rewrite T; cbn [projectTable tByteLength tByteBase]; rewrite !(@descriptor_table_cell G d) by exact R.
  unfold len8,base8; rewrite length_cell,base_cell; split.
  - eapply array_table_word_safe; [exact L|exact P|exact Arr|intros; apply length_cell_table; lia].
  - eapply array_table_word_safe; [exact L|exact P|exact Arr|intros; apply base_cell_table; lia].
Qed.
Lemma array_word_descriptors G c d p A a : LayoutOk G -> (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  ArrayAddresses G p A -> tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  dom64 (layoutTable G) a=true ->
  wordSafe A (descriptor d (tWordLength (tab c) a)) /\ wordSafe A (descriptor d (tHalfLength (tab c) a)) /\
  wordSafe A (descriptor d (tWordBase (tab c) a)).
Proof.
  intros L P Arr T R Dom; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo B].
  rewrite T; cbn [projectTable tWordLength tHalfLength tWordBase]; rewrite !(@descriptor_table_cell G d) by exact R.
  unfold len64,len32,base64; rewrite length_cell,halves_cell,base_cell; split; [|split].
  - eapply array_table_word_safe; [exact L|exact P|exact Arr|intros; apply length_cell_table; lia].
  - eapply array_table_word_safe; [exact L|exact P|exact Arr|intros; apply halves_cell_table; lia].
  - eapply array_table_word_safe; [exact L|exact P|exact Arr|intros; apply base_cell_table; lia].
Qed.
Theorem physical_array_byte_safe G c l d p A a : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat -> ArrayAddresses G p A ->
  dom8 (layoutTable G) a=true -> p<>pos8 (layoutTable G) a -> ByteSafe (exprContext c) (layoutWorld G) l d a A.
Proof.
  intros L M T R P Arr Dom Other; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as B.
  destruct (@array_byte_descriptors G c d p A a L P Arr T R Dom) as [Len Base].
  split; [exact Len|split; [exact Base|]].
  intros i I; cbn [layoutWorld byteBase]; rewrite address_offset; rewrite (mem_size8 M a Dom) in I.
  eapply array_addresses_other_safe with (q:=pos8 (layoutTable G) a); [exact L|exact P|lia|exact Other|exact Arr|].
  apply byte_array_iff; [exact B|unfold InByteArray; lia].
Qed.
Theorem physical_array_word_safe G c l d p A a : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  (p<nb (layoutTable G)+nw (layoutTable G))%nat -> ArrayAddresses G p A ->
  dom64 (layoutTable G) a=true -> p<>pos64 (layoutTable G) a -> WordSafe (exprContext c) (layoutWorld G) l d a A.
Proof.
  intros L M T R P Arr Dom Other; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo B].
  destruct (@array_word_descriptors G c d p A a L P Arr T R Dom) as [Len [Half Base]].
  split; [exact Len|split; [exact Half|split; [exact Base|]]].
  intros i I j J; rewrite declared_word_base by exact Dom; rewrite !address_offset; rewrite (mem_size64 M a Dom) in I.
  eapply array_addresses_other_safe with (q:=pos64 (layoutTable G) a); [exact L|exact P|exact B|exact Other|exact Arr|].
  apply word_array_iff; [exact Lo|unfold InWordArray; lia].
Qed.
Lemma physical_array_global_safe G d p A g : LayoutOk G -> (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  ArrayAddresses G p A -> U (regs d R15)=Z.of_nat (tableAddress G) -> (g<ng (layoutTable G))%nat ->
  wordSafe A (descriptor d (globOff (layoutTable G) g)).
Proof.
  intros L P Arr R B; rewrite (@descriptor_table_cell G d) by exact R; unfold tableCell; rewrite <-global_offset.
  eapply array_table_word_safe; [exact L|exact P|exact Arr|intros; apply global_in_table,global_cell; assumption].
Qed.
Lemma physical_array_rom_safe G d p A : LayoutOk G -> (p<nb (layoutTable G)+nw (layoutTable G))%nat ->
  ArrayAddresses G p A -> U (regs d R15)=Z.of_nat (tableAddress G) ->
  bytesSafe A (rom (layoutTable G)) (descriptor d (romBase (layoutTable G))).
Proof.
  intros L P Arr R; rewrite (@descriptor_table_cell G d) by exact R; rewrite rom_cell; intros i I; rewrite address_offset.
  eapply array_addresses_table_safe; [exact L|exact P|exact Arr|apply rom_byte_table,I].
Qed.
Print Assumptions physical_array_byte_safe.
Print Assumptions physical_array_word_safe.
End AguaLPhysicalArraySafety.
