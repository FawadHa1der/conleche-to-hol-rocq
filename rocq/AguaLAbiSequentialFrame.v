(** Derive the sequential entry's caller-byte frame from the actual stores.
    Ownership is retained throughout, including initially nonzero memory. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Frames
  AguaLTable AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLProtectedMemory
  AguaLExternalMask AguaLAbiLayout AguaLAbiMemoryFrame AguaLAbiGlobalRepresentation
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions AguaLAbiSequentialLayout
  AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialGlobals AguaLAbiSequentialInput.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Frames AguaLTable
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions AguaLPhysicalGlobalRegions AguaLProtectedMemory
  AguaLExternalMask AguaLAbiLayout AguaLAbiMemoryFrame AguaLAbiGlobalRepresentation
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialRegions AguaLAbiSequentialLayout
  AguaLAbiSequentialDescriptors AguaLAbiSequentialStores AguaLAbiSequentialGlobals AguaLAbiSequentialInput.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLAbiSequentialFrame.
Local Opaque Nat.pow abiSlot abiStack abiWords abiNeed.
Theorem seq_initialize_caller_frame t base size sp target original out hdrf ctlf hw :
  abiTabOk t=true -> SeqCall t base size sp target original ->
  MemoryOn (seqCallerMask sp) (dmem original)
    (seqInitializedMemory (regs original) t out hdrf ctlf hw (dmem original)).
Proof.
  intros Check Call; constructor; [intros q Own; apply seq_initialized_owned,Own|].
  intros q [x [X ->]].
  pose proof (seq_call_need _ _ _ _ _ _ Call) as Need.
  pose proof (seq_call_region_fit _ _ _ _ _ _ Call) as Fit.
  pose proof (seq_call_stack_fit _ _ _ _ _ _ Call) as StackFit.
  pose proof (seq_empty_geometry t base size Need Fit) as Geometry.
  pose proof (@abi_values_within_region t base size 0 0 0 0 Check Geometry).
  destruct (seq_call_caller _ _ _ _ _ _ Call x X) as [_ Away].
  eapply seq_initialized_outside; [exact (seq_call_base _ _ _ _ _ _ Call)|rewrite seq_values_length; lia|lia|].
  rewrite seq_values_length; lia.
Qed.
Theorem seq_global_caller_frame t base size sp target original out hdrf ctlf hw g value raw :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> SeqCall t base size sp target original -> g<ng t ->
  MemoryOn (seqCallerMask sp) raw
    (store 8 raw (address (globalAddress (seqLayout t base out hdrf ctlf hw) g)) (U value)).
Proof.
  intros Check Params Call Gg; constructor; [apply store_ownership|].
  intros q [x [X ->]]; apply store_outside; intros j J Same.
  pose proof (seq_call_need _ _ _ _ _ _ Call) as Need.
  pose proof (seq_call_region_fit _ _ _ _ _ _ Call) as Fit.
  pose proof (seq_call_stack_fit _ _ _ _ _ _ Call) as StackFit.
  destruct (seq_call_caller _ _ _ _ _ _ Call x X) as [_ Away].
  destruct (seq_region_separation t base size out hdrf ctlf hw x Check Params Need Fit Away) as [_ [_ NotTable]].
  pose proof (seq_layout_correct t base out hdrf ctlf hw Check Params ltac:(lia)) as Layout.
  assert (Cell:GlobalCell (seqLayout t base out hdrf ctlf hw) g x).
  { pose proof (@global_region_coordinate (seqLayout t base out hdrf ctlf hw) g (address x)
      Layout Gg ltac:(exists j; auto)) as C.
    rewrite bounded_coordinate in C by lia; exact C. }
  apply NotTable,global_in_table.
  unfold GlobalCell,globalAddress in Cell; unfold InGlobal; cbn [seqLayout layoutTable] in *; lia.
Qed.
Theorem seq_globals_caller_frame t base size sp target original out hdrf ctlf hw mode plo phi d :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> SeqCall t base size sp target original ->
  mode<ng t -> plo<ng t -> phi<ng t ->
  MemoryOn (seqCallerMask sp) (dmem d) (dmem (seqGlobalsState (seqLayout t base out hdrf ctlf hw) mode plo phi d)).
Proof.
  intros Check Params Call Mode Lo Hi; cbn [seqGlobalsState abiWritten setMem dmem setReg].
  pose proof (seq_global_caller_frame t base size sp target original out hdrf ctlf hw plo (regs d RSI) (dmem d)
    Check Params Call Lo) as First.
  pose proof (seq_global_caller_frame t base size sp target original out hdrf ctlf hw phi (regs d RDX)
    (store 8 (dmem d) (address (globalAddress (seqLayout t base out hdrf ctlf hw) plo)) (U (regs d RSI)))
    Check Params Call Hi) as Second.
  pose proof (seq_global_caller_frame t base size sp target original out hdrf ctlf hw mode (W 2)
    (store 8 (store 8 (dmem d) (address (globalAddress (seqLayout t base out hdrf ctlf hw) plo)) (U (regs d RSI)))
      (address (globalAddress (seqLayout t base out hdrf ctlf hw) phi)) (U (regs d RDX)))
    Check Params Call Mode) as Third.
  exact (memory_on_trans (memory_on_trans First Second) Third).
Qed.
Print Assumptions seq_globals_caller_frame.
End AguaLAbiSequentialFrame.
