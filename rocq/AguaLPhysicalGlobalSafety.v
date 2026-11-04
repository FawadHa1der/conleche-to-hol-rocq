(** The concrete physical global region satisfies the shared global-store
    separation contract, including complete other-object and local safety. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames AguaL AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLTableGlobalUpdate AguaLCompiledGlobalState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLPhysicalGlobalLocals AguaLPhysicalFrame AguaLTemporaryFit.
Import X64Words X64 X64Memory X64Frames AguaLCompileExpr AguaLCompileContext AguaLHeapView
  AguaLTable AguaLTableFacts AguaLTableGlobalUpdate AguaLCompiledGlobalState AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLPhysicalGlobalLocals AguaLPhysicalFrame AguaLTemporaryFit.
Set Implicit Arguments.
Module AguaLPhysicalGlobalSafety.
Lemma global_descriptor_safe G g x : LayoutOk G -> (g<ng (layoutTable G))%nat ->
  (forall i,(i<8)%nat -> InTable G (x+i) /\ (x+i<descriptorEnd G)%nat) ->
  wordSafe (region (address (globalAddress G g)) 8) (address x).
Proof.
  intros L Gg Desc i I; rewrite address_offset; destruct (Desc i I) as [Tab End].
  apply global_region_away; [exact L|exact Gg|eapply table_address_bound; eauto|apply descriptor_not_global_cell,End].
Qed.
Theorem physical_global_rest G c l d g : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> (g<ng (layoutTable G))%nat ->
  GlobalRestSafe c (layoutTable G) (layoutWorld G) l d g (region (address (globalAddress G g)) 8).
Proof.
  intros L M T R Gg; constructor.
  - intros a Dom; pose proof (@table_pos8_bounds (layoutTable G) a Dom) as P.
    unfold ByteSafe; change (wordSafe (region (address (globalAddress G g)) 8) (descriptor d (tByteLength (tab c) a)) /\
      wordSafe (region (address (globalAddress G g)) 8) (descriptor d (tByteBase (tab c) a)) /\ bytesSafe (region (address (globalAddress G g)) 8) (AguaL.bytes (AguaL.heap l) a) (byteBase (layoutWorld G) a)).
    rewrite T; cbn [projectTable tByteLength tByteBase]; rewrite !(@descriptor_table_cell G d) by exact R.
    unfold len8,base8; rewrite length_cell,base_cell; split; [|split].
    + apply global_descriptor_safe; [exact L|exact Gg|intros; split; [apply length_cell_table|apply length_cell_descriptor]; lia].
    + apply global_descriptor_safe; [exact L|exact Gg|intros; split; [apply base_cell_table|apply base_cell_descriptor]; lia].
    + intros i I; cbn [layoutWorld byteBase]; rewrite address_offset; rewrite (mem_size8 M a Dom) in I.
      apply global_region_away; [exact L|exact Gg|apply byte_cell_bound; assumption|].
      apply array_not_global_cell; [exact L|exact Gg|apply byte_cell_array; assumption].
  - intros a Dom; pose proof (@table_pos64_bounds (layoutTable G) a Dom) as [Lo P].
    unfold WordSafe; change (wordSafe (region (address (globalAddress G g)) 8) (descriptor d (tWordLength (tab c) a)) /\
      wordSafe (region (address (globalAddress G g)) 8) (descriptor d (tHalfLength (tab c) a)) /\ wordSafe (region (address (globalAddress G g)) 8) (descriptor d (tWordBase (tab c) a)) /\
      wordsSafe (region (address (globalAddress G g)) 8) (AguaL.words (AguaL.heap l) a) (wordBase (layoutWorld G) a)).
    rewrite T; cbn [projectTable tWordLength tHalfLength tWordBase]; rewrite !(@descriptor_table_cell G d) by exact R.
    unfold len64,len32,base64; rewrite length_cell,halves_cell,base_cell; split; [|split; [|split]].
    + apply global_descriptor_safe; [exact L|exact Gg|intros; split; [apply length_cell_table|apply length_cell_descriptor]; lia].
    + apply global_descriptor_safe; [exact L|exact Gg|intros; split; [apply halves_cell_table|apply halves_cell_descriptor]; lia].
    + apply global_descriptor_safe; [exact L|exact Gg|intros; split; [apply base_cell_table|apply base_cell_descriptor]; lia].
    + intros i I j J; rewrite declared_word_base by exact Dom; rewrite !address_offset; rewrite (mem_size64 M a Dom) in I.
      apply global_region_away; [exact L|exact Gg|apply word_cell_bound; assumption|].
      apply array_not_global_cell; [exact L|exact Gg|apply word_cell_array; assumption].
  - intros h H Other; rewrite (@descriptor_table_cell G d) by exact R; unfold tableCell; rewrite <-global_offset; fold (address (globalAddress G h)).
    intros i I; rewrite address_offset; apply global_region_away; [exact L|exact Gg| |apply other_global_not_cell; assumption].
    eapply table_address_bound; [exact L|apply global_in_table,global_cell; assumption].
  - rewrite (@descriptor_table_cell G d) by exact R; rewrite rom_cell; intros i I; rewrite address_offset.
    apply global_region_away; [exact L|exact Gg| |apply descriptor_not_global_cell,rom_byte_descriptor,I].
    eapply table_address_bound; [exact L|apply rom_byte_table,I].
Qed.
Theorem physical_global_write_safe G c l d F g : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> FrameBounds G d F -> SlotFit c F ->
  (g<ng (layoutTable G))%nat -> GlobalWriteSafe c (layoutTable G) (layoutWorld G) l d g.
Proof.
  intros L M T R Bounds Slots Gg; unfold GlobalWriteSafe,globalRegion; rewrite T; cbn [projectTable tGlobal].
  rewrite (@descriptor_table_cell G d) by exact R; unfold tableCell; rewrite <-global_offset; fold (address (globalAddress G g)); split.
  - apply physical_global_rest; assumption.
  - eapply physical_global_locals_safe; eauto.
Qed.
Print Assumptions physical_global_write_safe.
End AguaLPhysicalGlobalSafety.
