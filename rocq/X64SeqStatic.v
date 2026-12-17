(** Static continuation at the actual ca_check_seq entry. The caller
    supplies the concrete state after CALL, including the word that
    returns to ca_drv_done. Its RSI and RDX select the sequential range.
    Relating this Host execution to a loaded numeric drive is separate. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64MemoryOwnership
  AguaL AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialLayout
  AguaLAbiSequentialExecute AguaLAbiSequentialDriverFrame AguaLAbiDriverMask
  AguaLExternalMask AguaLTrampolineExit AguaLTrampolineExitFrame
  AguaLDriverSavedWords AguaLDriverCallerWord AguaLDriverFirstReturned
  AguaLDriverFinish AguaLDriverFinishPreserved.
Import ListNotations X64Words X64 X64Parse X64Layout X64MemoryOwnership
  AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiLayout AguaLAbiCall
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialLayout
  AguaLAbiSequentialExecute AguaLAbiSequentialDriverFrame AguaLAbiDriverMask
  AguaLExternalMask AguaLTrampolineExit AguaLTrampolineExitFrame
  AguaLDriverSavedWords AguaLDriverCallerWord AguaLDriverFirstReturned
  AguaLDriverFinish AguaLDriverFinishPreserved.
Open Scope string_scope.
Unset Implicit Arguments.
Module X64SeqStatic.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM.

Theorem seq_static_return program (h:Host program) t p entry fd finishSite entrySite programSite
    base size ip pp sp input pins target original d mode plo phi out hdrf ctlf hw m :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> programWF t p=true ->
  AguaL.lookup p entry=Some fd -> AguaL.nparams fd=0%nat -> minimumTableCheck t=true ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  Segment program entrySite (seqEntryCode t base mode plo phi out hdrf ctlf hw) ->
  Segment program programSite (compileProgram t p entry) ->
  Segment program finishSite (driverFinishCode (address (abiNeed t))) ->
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  SeqCall t base size sp (addrOf h finishSite) d ->
  MemRel (abiLayout t base ip (List.length input) pp (List.length pins)) m (dmem d) ->
  DriverWords t base (regs original R15) target (dmem d) ->
  PreservesOwnership (dmem original) (dmem d) ->
  (regs d R15=address base /\ regs d RBX=regs original RBX /\
   regs d R12=regs original R12 /\ regs d R13=regs original R13 /\
   regs d R14=regs original R14 /\ regs d RBP=regs original RBP) ->
  Eventually (hostExecutable h)
    (ReturnedAt (seqLayout t base out hdrf ctlf hw) sp original target
      (AguaL.run p abiFuelM entry []
        (seqMem m mode plo phi out hdrf ctlf hw (regs d RSI) (regs d RDX))))
    (State d (labels (hostExecutable h) "ca_check_seq")).
Proof.
  intros Check Params WF Lookup Arity Minimum Mode Lo Hi Entry Program Finish Call Need
    Second Memory Words Own (Base & BX & V12 & V13 & V14 & BP).
  pose proof (@seq_driver_frame_correct program h t p entry fd entrySite programSite
    base size ip (List.length input) pp (List.length pins) sp (addrOf h finishSite) d
    mode plo phi out hdrf ctlf hw m Check Params WF Lookup Arity Minimum Mode Lo Hi
    Entry Program Second Memory Need) as Run.
  eapply eventually_trans; [exact Run|].
  intros [after location] [[At Return] Mask].
  cbn [pc machine] in At,Return,Mask. subst location.
  assert (Saved : DriverPreserved t base sp original target after).
  { constructor.
    - exact (returned_stack Return).
    - exact (eq_trans (returned_r15 Return) Base).
    - exact (eq_trans (returned_rbx Return) BX).
    - exact (eq_trans (returned_r12 Return) V12).
    - exact (eq_trans (returned_r13 Return) V13).
    - exact (eq_trans (returned_r14 Return) V14).
    - exact (eq_trans (returned_rbp Return) BP).
    - exact (@driver_words_frame t base (regs original R15) target _ _ Mask Words).
    - exact (@ownership_trans _ _ _ Own (mask_owns Mask)). }
  eapply driver_finish_preserved.
  - exact Call.
  - apply seq_layout_correct; [exact Check|exact Params|].
    pose proof (call_region_fit Call). unfold drvNeed in Need. lia.
  - exact (driver_seq_return_word t base size sp (addrOf h finishSite) d out hdrf ctlf hw
      Check Params Second).
  - exact Saved.
  - exact (returned_outcome Return).
  - exact Finish.
Qed.
End X64SeqStatic.
