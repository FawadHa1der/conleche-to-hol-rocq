(** Restore full physical MemRel from the command's shared table result and
    proved protected-memory post. This covers all descriptor positions and
    preserves ownership, beyond just the fields read by the next command. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory AguaL AguaLBceFacts AguaLHeapView AguaLTable AguaLTableState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLProtectedMemory AguaLPhysicalDescriptorPost
  AguaLPhysicalFrame AguaLStatementPost.
Import X64Words X64 X64Memory AguaLBceFacts AguaLHeapView AguaLTable AguaLTableState
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalTableState AguaLProtectedMemory AguaLPhysicalDescriptorPost
  AguaLPhysicalFrame AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalMemoryPost.
Theorem physical_table_post G c l l' d u top : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) -> SameSizes l l' ->
  TableState c (layoutTable G) (layoutWorld G) l' u -> U (regs u R15)=Z.of_nat (tableAddress G) ->
  Pres G top (dmem d) (dmem u) -> (top<=stackHigh G)%nat -> MemRel G (AguaL.heap l') (dmem u).
Proof.
  intros L M Sizes Table R Pres Top; constructor.
  - intros a Dom; rewrite (proj1 Sizes a); exact (mem_size8 M a Dom).
  - intros a Dom; rewrite (proj2 Sizes a); exact (mem_size64 M a Dom).
  - intros a Dom i b At; pose proof (byteContents (table_bytes Table a Dom) i At) as Contents.
    cbn [layoutWorld byteBase] in Contents; now rewrite address_offset in Contents.
  - intros a Dom i v At; pose proof (wordContents (table_words Table a Dom) i At) as Contents.
    rewrite declared_word_base in Contents by exact Dom; now rewrite address_offset in Contents.
  - rewrite (@limit_preserved G top (dmem d) (dmem u) L Pres Top); exact (mem_limit M).
  - intros p P; rewrite (@base_preserved G top (dmem d) (dmem u) p L Pres Top P); exact (mem_base M P).
  - intros p P; rewrite (@length_preserved G top (dmem d) (dmem u) p L Pres Top P); exact (mem_length M P).
  - intros p Lo P; rewrite (@halves_preserved G top (dmem d) (dmem u) p L Pres Top P); exact (mem_halves M Lo P).
  - intros i b At; pose proof (table_rom_data Table i At) as Contents.
    rewrite (@descriptor_table_cell G u) in Contents by exact R; rewrite rom_cell,address_offset in Contents; exact Contents.
  - intros x X; apply (pres_grows Pres),(mem_stack M),X.
  - intros x X; apply (pres_grows Pres),(mem_result M),X.
  - intros g Gg; pose proof (table_globals Table Gg) as Read.
    rewrite (@descriptor_table_cell G u) in Read by exact R; unfold tableCell in Read; rewrite <-global_offset in Read; exact Read.
Qed.
Theorem physical_statement_post G c l l' d u F : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  FrameBounds G d F -> SameSizes l l' -> TableState c (layoutTable G) (layoutWorld G) l' u ->
  U (regs d R15)=Z.of_nat (tableAddress G) -> SPost G F d u -> MemRel G (AguaL.heap l') (dmem u).
Proof.
  intros L M Bounds Sizes Table R Post; eapply physical_table_post; [exact L|exact M|exact Sizes|exact Table|
    rewrite (sp_table Post); exact R|exact (sp_memory Post)|unfold FrameBounds in Bounds; lia].
Qed.
Print Assumptions physical_table_post.
Print Assumptions physical_statement_post.
End AguaLPhysicalMemoryPost.
