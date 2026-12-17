(** Specialize the sequential entry and driver epilogue to the exact
    linked checker. Only the original physical call and the state
    at ca_check_seq are needed. No assumption about phase B's result
    or its source fuel is made. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Memory X64MemoryOwnership
  X64InternalImage X64ReplyRows X64ReplyRoute X64SeqStatic
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiCall AguaLAbiSequential AguaLAbiSequentialCall
  AguaLDriverSavedWords AguaLInlineRun AguaLInlineOutcome
  X64Artifact AguaL AguaCheckerTable AguaCheckerInlinedProgram AguaCheckerInlinedPart005
  AguaCheckerSourceProgram AguaCheckerWF AguaCheckerEntry AguaCheckerArtifactLink
  AguaCheckerAbi AguaCheckerSequentialCode AguaCheckerSequentialLink
  AguaCheckerInlineProgram AguaCheckerCallExecution AguaCheckerCompleteDriverCode
  AguaCheckerCompleteDriverLink AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Parse X64Layout X64Memory X64MemoryOwnership
  X64InternalImage X64ReplyRows X64ReplyRoute X64SeqStatic
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLTrampolineExit
  AguaLAbiLayout AguaLAbiCall AguaLAbiSequential AguaLAbiSequentialCall
  AguaLDriverSavedWords AguaLInlineRun AguaLInlineOutcome.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64SeqHost.

Lemma sequential_address b : checkerLabel b "ca_check_seq" = seqPC b.
Proof.
  refine (indexed_pc "ca_check_seq" 86638 b _ _).
  - vm_compute. reflexivity.
  - intro E. apply (f_equal U) in E. rewrite !U_W in E. discriminate.
Qed.

Lemma epilogue_address b : checkerLabel b "ca_drv_done" = donePC b.
Proof.
  unfold donePC, routeStart, offset. rewrite U_W, W_add_mod.
  replace (b + 1675117 + Z.of_nat 42) with (b + 1675159) by lia.
  refine (indexed_pc "ca_drv_done" 174683 b _ _).
  - vm_compute. reflexivity.
  - intro E. apply (f_equal U) in E. rewrite !U_W in E. discriminate.
Qed.

Local Opaque abiNeed drvNeed checkerTable checkerFile checkerLabel
  AguaCheckerInlinedProgram AguaCheckerSourceProgram abiFuelM abiFuel.

Definition Saved base original d :=
  regs d R15 = address base /\ regs d RBX = regs original RBX /\
  regs d R12 = regs original R12 /\ regs d R13 = regs original R13 /\
  regs d R14 = regs original R14 /\ regs d RBP = regs original RBP.

Definition SecondPost base sp original target hi m :=
  ReturnedAt (seqLayout checkerTable base 240 241 242 132)
    sp original target (checkerDriverSecond hi m).

Lemma second_source hi m :
  RunRef (checkerDriverSecond hi m)
    (AguaL.run AguaCheckerInlinedProgram abiFuelM "check" []
      (seqMem m 8 9 11 240 241 242 132 (W 0) hi)).
Proof.
  unfold checkerDriverSecond. rewrite <- checker_source_fuel.
  apply checker_inlined_run_ref.
Qed.

Theorem second_host b (h : Host (code checkerFile))
    base size ip pp sp input pins target original d m :
  labels (hostExecutable h) = checkerLabel b ->
  AbiCall base size ip pp sp input pins target original ->
  (drvNeed checkerTable <= size)%nat ->
  SeqCall checkerTable base size sp (donePC b) d ->
  MemRel (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) m (dmem d) ->
  DriverWords checkerTable base (regs original R15) target (dmem d) ->
  PreservesOwnership (dmem original) (dmem d) -> Saved base original d -> regs d RSI = W 0 ->
  Eventually (hostExecutable h) (SecondPost base sp original target (regs d RDX) m)
    (State d (seqPC b)).
Proof.
  intros Labels Call Need Seq Heap Words Own Same Zero.
  destruct checker_complete_driver_segment as [start Whole].
  destruct (checkerSeq_segment base) as [entry Entry].
  destruct checker_compiled_program_segment as [site Program].
  destruct checker_sequential_globals as [Mode [Lo Hi]].
  assert (Done : donePC b = addrOf h (start+23)%nat).
  { rewrite <- epilogue_address, <- Labels.
    replace (start+23)%nat with (Datatypes.S (start+22)) by lia.
    exact (checker_complete_driver_label h start 22 "ca_drv_done" Whole checker_driver_done_label). }
  rewrite Done in Seq.
  pose proof (seq_static_return (code checkerFile) h checkerTable AguaCheckerInlinedProgram
    "check" AguaCheckerInlinedFn0173 (start+23)%nat entry site
    base size ip pp sp input pins target original d 8 9 11 240 241 242 132 m
    checker_abi_table_valid checker_sequential_parameters checker_program_wf
    checker_entry_lookup checker_entry_arity checker_minimum_valid Mode Lo Hi Entry Program
    (@checker_driver_finish_segment _ _ Whole) Call Need Seq Heap Words Own Same) as Run.
  rewrite Labels, sequential_address, Zero in Run.
  exact (@eventually_returned_ref _ _ _ _ _ _ _ _ (second_source (regs d RDX) m) Run).
Qed.
End X64SeqHost.
