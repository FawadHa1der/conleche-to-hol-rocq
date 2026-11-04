(** The actual emitted global MOV store satisfies the physical source update
    and upstream statement postcondition, including protected caller memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Memory X64MemoryOwnership X64Hoare X64Frames X64StoreValues
  AguaL AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLCompileContext AguaLHeapView AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalGlobalRegions AguaLPhysicalGlobalMemory AguaLProtectedMemory AguaLStatementPost AguaLTier AguaLLocalState AguaLAllocationFacts AguaLCommandRegisters AguaLDirectReturnFacts AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalGlobalLocals.
Import ListNotations X64Words X64 X64Parse X64Memory X64MemoryOwnership X64Hoare X64Frames X64StoreValues
  AguaLCompilerLeaf AguaLCompileExpr AguaLOperands AguaLCompileContext AguaLHeapView AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalTableState AguaLPhysicalGlobalRegions AguaLPhysicalGlobalMemory AguaLProtectedMemory AguaLStatementPost AguaLTier AguaLLocalState AguaLAllocationFacts AguaLCommandRegisters AguaLDirectReturnFacts AguaLPhysicalFrame AguaLTemporaryFit AguaLPhysicalGlobalLocals.
Set Implicit Arguments.
Module AguaLPhysicalGlobalWriteState.
Theorem physical_global_write_state G c l d F g value : LayoutOk G -> MemRel G (AguaL.heap l) (dmem d) ->
  tab c=projectTable (layoutTable G) -> U (regs d R15)=Z.of_nat (tableAddress G) -> (g<ng (layoutTable G))%nat ->
  FrameBounds G d F -> SlotFit c F -> AllocationGood c -> LocalsAt c l d -> CachedTier (exprContext c) l d ->
  regs d RAX=value ->
  Triple [movMR (slot R15 (tGlobal (tab c) g)) RAX] (fun u=>u=d)
    (fun u=>MemRel G (AguaL.setGlobal (AguaL.heap l) g value) (dmem u) /\ SPost G F d u /\ LocalsAt c l u /\ CachedTier (exprContext c) l u).
Proof.
  intros L M T R Gg Bounds Slots Good Loc Cache AX.
  assert (Addr : addr d (slot R15 (tGlobal (tab c) g))=address (globalAddress G g)).
  { change (descriptor d (tGlobal (tab c) g)=address (globalAddress G g)); rewrite T.
    rewrite (@descriptor_table_cell G d) by exact R; change (tableCell G (globOff (layoutTable G) g)=address (globalAddress G g)); unfold tableCell; rewrite <-global_offset; reflexivity. }
  eapply triple_weaken with (Q:=fun u=>u=storedValue 8 d (slot R15 (tGlobal (tab c) g)) value).
  - intros u Eq; exact Eq.
  - intros u Eq; subst u.
    set (last:=setMem d (store 8 (dmem d) (address (globalAddress G g)) (U value))).
    assert (Local : LocalsAt c l last /\ CachedTier (exprContext c) l last).
    { eapply physical_global_local_frame; [exact L|exact Bounds|exact Slots|exact Gg|exact Good|exact Loc|exact Cache|].
      apply X64FullFrame.X64FullFrame.full_from_memory; [apply scratch_in_pool|apply frame_store]. }
    change (MemRel G (AguaL.setGlobal (AguaL.heap l) g value)
      (store 8 (dmem d) (addr d (slot R15 (tGlobal (tab c) g))) (U value)) /\
      SPost G F d (setMem d (store 8 (dmem d) (addr d (slot R15 (tGlobal (tab c) g))) (U value))) /\
      LocalsAt c l (setMem d (store 8 (dmem d) (addr d (slot R15 (tGlobal (tab c) g))) (U value))) /\
      CachedTier (exprContext c) l (setMem d (store 8 (dmem d) (addr d (slot R15 (tGlobal (tab c) g))) (U value)))).
    rewrite Addr; split.
    + eapply physical_global_memory with (d:=d) (u:=setMem d (store 8 (dmem d) (address (globalAddress G g)) (U value))); [exact L|exact M|exact Gg|apply frame_store|apply store_ownership|apply load_store_word].
    + split; [|exact Local]. constructor; try reflexivity.
      eapply pres_of_memory_frame with (d:=d) (u:=setMem d (store 8 (dmem d) (address (globalAddress G g)) (U value))); [apply store_ownership|apply frame_store|].
      intros q Q; eapply global_region_writable; eauto.
  - eapply word_store_exact; [cbn [operandValue]; now rewrite AX|].
    rewrite Addr; exists (U (AguaL.globals (AguaL.heap l) g)); exact (mem_global M Gg).
Qed.
Print Assumptions physical_global_write_state.
End AguaLPhysicalGlobalWriteState.
