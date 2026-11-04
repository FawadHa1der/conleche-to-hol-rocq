(** Physical result-area writes preserve all source-observable table, ROM,
    global and array contents. Separation follows from the actual layout. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLTableState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLPhysicalResultRegions.
Import X64Words X64 X64Memory X64MemoryFrames AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLTableState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLPhysicalResultRegions.
Set Implicit Arguments.
Module AguaLPhysicalResultSafety.
Lemma result_safe_table G A x : LayoutOk G -> ResultAddresses G A -> InTable G x -> ~InResult G x -> ~A (address x).
Proof.
  intros L Result Tab Not Aq; specialize (Result _ Aq); rewrite address_value,Nat2Z.id in Result by (eapply table_address_bound; eauto).
  exact (Not Result).
Qed.
Lemma result_safe_array G A x : LayoutOk G -> ResultAddresses G A -> InArrays G x ->
  (Z.of_nat x<wordModulus)%Z -> ~A (address x).
Proof.
  intros L Result Arr B Aq; specialize (Result _ Aq); rewrite address_value,Nat2Z.id in Result by exact B.
  exact (@result_not_array G x L Arr Result).
Qed.
Lemma result_safe_descriptor_word G A x : LayoutOk G -> ResultAddresses G A ->
  (forall i,(i<8)%nat -> InDescriptor G (x+i)) -> wordSafe A (address x).
Proof.
  intros L Result Desc i I; rewrite address_offset; eapply result_safe_table; [exact L|exact Result| |].
  - destruct (Desc i I); unfold InTable,tableEnd,globalStart,resultStart; lia.
  - apply result_not_descriptor; exact (proj2 (Desc i I)).
Qed.
Theorem physical_result_table_safe G c l d A : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> ResultAddresses G A ->
  TableSafe c (layoutTable G) (layoutWorld G) l d A.
Proof.
  intros L M T R St; constructor.
  - intros a Dom; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
    unfold ByteSafe; change (wordSafe A (descriptor d (tByteLength (tab c) a)) /\
      wordSafe A (descriptor d (tByteBase (tab c) a)) /\ bytesSafe A (AguaL.bytes (AguaL.heap l) a) (byteBase (layoutWorld G) a)).
    rewrite T; cbn [projectTable tByteLength tByteBase]; rewrite !(@descriptor_table_cell G d) by exact R.
    unfold len8,base8; rewrite length_cell,base_cell; split; [|split].
    + apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros i I; unfold InDescriptor,lengthAddress,descriptorEnd; lia].
    + apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros i I; unfold InDescriptor,baseAddress,descriptorEnd; lia].
    + intros i I; cbn [layoutWorld byteBase]; rewrite address_offset; rewrite (mem_size8 M a Dom) in I.
      eapply result_safe_array; [exact L|exact St|apply byte_cell_array; assumption|apply byte_cell_bound; assumption].
  - intros a Dom; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B].
    unfold WordSafe; change (wordSafe A (descriptor d (tWordLength (tab c) a)) /\
      wordSafe A (descriptor d (tHalfLength (tab c) a)) /\ wordSafe A (descriptor d (tWordBase (tab c) a)) /\
      wordsSafe A (AguaL.words (AguaL.heap l) a) (wordBase (layoutWorld G) a)).
    rewrite T; cbn [projectTable tWordLength tHalfLength tWordBase]; rewrite !(@descriptor_table_cell G d) by exact R.
    unfold len64,len32,base64; rewrite length_cell,halves_cell,base_cell; split; [|split; [|split]].
    + apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros i I; unfold InDescriptor,lengthAddress,descriptorEnd; lia].
    + apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros i I; unfold InDescriptor,halvesAddress,descriptorEnd; lia].
    + apply result_safe_descriptor_word with (G:=G); [exact L|exact St|intros i I; unfold InDescriptor,baseAddress,descriptorEnd; lia].
    + intros i I j J; rewrite declared_word_base by exact Dom; rewrite !address_offset; rewrite (mem_size64 M a Dom) in I.
      eapply result_safe_array; [exact L|exact St|apply word_cell_array; assumption|apply word_cell_bound; assumption].
  - intros g B; rewrite (@descriptor_table_cell G d) by exact R; unfold tableCell; rewrite <-global_offset.
    fold (address (globalAddress G g)); intros i I; rewrite address_offset; eapply result_safe_table; [exact L|exact St|apply global_in_table,global_cell; assumption|].
    apply global_not_result,global_cell; assumption.
  - rewrite (@descriptor_table_cell G d) by exact R; rewrite rom_cell; intros i I; rewrite address_offset.
    eapply result_safe_table; [exact L|exact St|apply rom_byte_table,I|apply result_not_descriptor,rom_byte_descriptor,I].
Qed.
Print Assumptions physical_result_table_safe.
End AguaLPhysicalResultSafety.
