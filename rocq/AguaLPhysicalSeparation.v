(** Layout separation discharges TableSafe for every write footprint inside
    the mapped L stack; callers do not supply descriptor-by-descriptor safety. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames AguaL AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLTableState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions.
Import X64Words X64 X64Memory X64MemoryFrames AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLTableState AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLPhysicalRegions.
Set Implicit Arguments.
Module AguaLPhysicalSeparation.
Definition StackAddresses G (A : word -> Prop) := forall q,A q -> InStack G (Z.to_nat (U q)).
Lemma stack_safe_table G A x : LayoutOk G -> StackAddresses G A -> InTable G x -> ~A (address x).
Proof.
  intros L St Tab Aq; specialize (St _ Aq); rewrite address_value,Nat2Z.id in St by (eapply table_address_bound; eauto).
  exact (@layout_table_stack G L x Tab St).
Qed.
Lemma stack_safe_array G A x : LayoutOk G -> StackAddresses G A -> InArrays G x ->
  (Z.of_nat x<wordModulus)%Z -> ~A (address x).
Proof.
  intros L St Arr B Aq; specialize (St _ Aq); rewrite address_value,Nat2Z.id in St by exact B.
  exact (@layout_stack_array G L x St Arr).
Qed.
Lemma stack_safe_word G A x : LayoutOk G -> StackAddresses G A ->
  (forall i,(i<8)%nat -> InTable G (x+i)) -> wordSafe A (address x).
Proof. intros L St Table i I; rewrite address_offset; eapply stack_safe_table; [exact L|exact St|apply Table,I]. Qed.
Theorem physical_stack_table_safe G c l d A : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> StackAddresses G A ->
  TableSafe c (layoutTable G) (layoutWorld G) l d A.
Proof.
  intros L M T R St; constructor.
  - intros a Dom; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
    unfold ByteSafe; change (wordSafe A (descriptor d (tByteLength (tab c) a)) /\
      wordSafe A (descriptor d (tByteBase (tab c) a)) /\ bytesSafe A (AguaL.bytes (AguaL.heap l) a) (byteBase (layoutWorld G) a)).
    rewrite T; cbn [projectTable tByteLength tByteBase]; rewrite !(@descriptor_table_cell G d) by exact R.
    unfold len8,base8; rewrite length_cell,base_cell; split; [|split].
    + apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply length_cell_table; lia].
    + apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply base_cell_table; lia].
    + intros i I; cbn [layoutWorld byteBase]; rewrite address_offset; rewrite (mem_size8 M a Dom) in I.
      eapply stack_safe_array; [exact L|exact St|apply byte_cell_array; assumption|apply byte_cell_bound; assumption].
  - intros a Dom; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [P B].
    unfold WordSafe; change (wordSafe A (descriptor d (tWordLength (tab c) a)) /\
      wordSafe A (descriptor d (tHalfLength (tab c) a)) /\ wordSafe A (descriptor d (tWordBase (tab c) a)) /\
      wordsSafe A (AguaL.words (AguaL.heap l) a) (wordBase (layoutWorld G) a)).
    rewrite T; cbn [projectTable tWordLength tHalfLength tWordBase]; rewrite !(@descriptor_table_cell G d) by exact R.
    unfold len64,len32,base64; rewrite length_cell,halves_cell,base_cell; split; [|split; [|split]].
    + apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply length_cell_table; lia].
    + apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply halves_cell_table; lia].
    + apply stack_safe_word with (G:=G); [exact L|exact St|intros; apply base_cell_table; lia].
    + intros i I j J; rewrite declared_word_base by exact Dom; rewrite !address_offset; rewrite (mem_size64 M a Dom) in I.
      eapply stack_safe_array; [exact L|exact St|apply word_cell_array; assumption|apply word_cell_bound; assumption].
  - intros g B; rewrite (@descriptor_table_cell G d) by exact R; unfold tableCell; rewrite <-global_offset.
    apply stack_safe_word with (G:=G); [exact L|exact St|intros i I; apply global_in_table,global_cell; assumption].
  - rewrite (@descriptor_table_cell G d) by exact R; rewrite rom_cell; intros i I; rewrite address_offset.
    eapply stack_safe_table; [exact L|exact St|apply rom_byte_table,I].
Qed.
Print Assumptions physical_stack_table_safe.
End AguaLPhysicalSeparation.
