(** The actual emitted global MOV store satisfies the physical source update
    and upstream statement postcondition, including protected caller memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64MemoryOwnership X64Hoare X64Frames X64StoreValues
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLCompileContext AguaLHeapView AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalGlobalRegions AguaLPhysicalGlobalMemory AguaLProtectedMemory AguaLStatementPost.
Import ListNotations X64Words X64 X64Parse X64Memory X64MemoryOwnership X64Hoare X64Frames X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLCompileContext AguaLHeapView AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalGlobalRegions AguaLPhysicalGlobalMemory AguaLProtectedMemory AguaLStatementPost.
Set Implicit Arguments.
Module AguaLPhysicalGlobalWrite.
Theorem physical_global_write G c m d F g value : LayoutOk G -> MemRel G m (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> (g<ng (layoutTable G))%nat ->
  regs d RAX=value ->
  Triple [movMR (slot R15 (tGlobal (tab c) g)) RAX] (fun u=>u=d)
    (fun u=>MemRel G (AguaL.setGlobal m g value) (dmem u) /\ SPost G F d u).
Proof.
  intros L M T R Gg AX.
  assert (Addr : addr d (slot R15 (tGlobal (tab c) g))=address (globalAddress G g)).
  { change (descriptor d (tGlobal (tab c) g)=address (globalAddress G g)); rewrite T.
    rewrite (@descriptor_table_cell G d) by exact R; change (tableCell G (globOff (layoutTable G) g)=address (globalAddress G g)); unfold tableCell; rewrite <-global_offset; reflexivity. }
  eapply triple_weaken with (Q:=fun u=>u=storedValue 8 d (slot R15 (tGlobal (tab c) g)) value).
  - intros u Eq; exact Eq.
  - intros u Eq; subst u.
    change (MemRel G (AguaL.setGlobal m g value)
      (store 8 (dmem d) (addr d (slot R15 (tGlobal (tab c) g))) (U value)) /\
      SPost G F d (setMem d (store 8 (dmem d) (addr d (slot R15 (tGlobal (tab c) g))) (U value)))).
    rewrite Addr; split.
    + eapply physical_global_memory with (d:=d) (u:=setMem d (store 8 (dmem d) (address (globalAddress G g)) (U value))); [exact L|exact M|exact Gg|apply frame_store|apply store_ownership|apply load_store_word].
    + constructor; try reflexivity.
      eapply pres_of_memory_frame with (d:=d) (u:=setMem d (store 8 (dmem d) (address (globalAddress G g)) (U value))); [apply store_ownership|apply frame_store|].
      intros q Q; eapply global_region_writable; eauto.
  - eapply word_store_exact; [cbn [operandValue]; now rewrite AX|].
    rewrite Addr; exists (U (AguaL.globals m g)); exact (mem_global M Gg).
Qed.
Print Assumptions physical_global_write.
End AguaLPhysicalGlobalWrite.
