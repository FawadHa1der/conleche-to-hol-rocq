(** Execute phase-B argument preparation, its real CALL, the entire
    recursive compiled checker, and ca_drv_done through the original RET.
    All physical call/finish premises follow from the first return state. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64CallHoare X64MemoryOwnership
  AguaL AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiCall AguaLAbiLayoutOk AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialLayout
  AguaLAbiSequentialExecute AguaLAbiSequentialDriverFrame AguaLAbiDriverMask AguaLExternalMask AguaLTrampolineExit AguaLTrampolineExitFrame
  AguaLDriverSavedWords AguaLDriverCallerWord AguaLDriverFirstReturned AguaLDriverNextState AguaLDriverSecondCall
  AguaLDriverSecondMemory AguaLDriverSecondReturned AguaLDriverFinish AguaLDriverFinishPreserved.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64CallHoare X64MemoryOwnership
  AguaLTable AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiCall AguaLAbiLayoutOk AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialLayout
  AguaLAbiSequentialExecute AguaLAbiSequentialDriverFrame AguaLAbiDriverMask AguaLExternalMask AguaLTrampolineExit AguaLTrampolineExitFrame
  AguaLDriverSavedWords AguaLDriverCallerWord AguaLDriverFirstReturned AguaLDriverNextState AguaLDriverSecondCall
  AguaLDriverSecondMemory AguaLDriverSecondReturned AguaLDriverFinish AguaLDriverFinishPreserved.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLDriverSecondExecution.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM driverNextState driverSecondState.
Definition driverSecondRun (t:descriptorTable) p entry mode plo phi out hdrf ctlf hw m d :=
  AguaL.run p abiFuelM entry [] (seqMem m mode plo phi out hdrf ctlf hw (W 0) (sub (regs d RAX) (regs d RCX))).
Theorem driver_second_execution program (h:Host program) t p entry fd site finishSite entrySite programSite
    base size ip pp sp input pins target original d mode plo phi out hdrf ctlf hw m :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> programWF t p=true ->
  AguaL.lookup p entry=Some fd -> AguaL.nparams fd=0%nat -> minimumTableCheck t=true ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  Segment program site driverNextCode -> Segment program (site+4) [Instruction (Call "ca_check_seq")] ->
  Segment program entrySite (seqEntryCode t base mode plo phi out hdrf ctlf hw) ->
  Segment program programSite (compileProgram t p entry) ->
  Segment program finishSite (driverFinishCode (address (abiNeed t))) ->
  addrOf h (Datatypes.S (site+4))=addrOf h finishSite ->
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  DriverPreserved t base sp original target d ->
  MemRel (abiLayout t base ip (List.length input) pp (List.length pins)) m (dmem d) ->
  Eventually (hostExecutable h)
    (ReturnedAt (seqLayout t base out hdrf ctlf hw) sp original target
      (driverSecondRun t p entry mode plo phi out hdrf ctlf hw m d)) (State d (addrOf h site)).
Proof.
  intros Check Params WF Lookup Arity Minimum Mode Lo Hi Code CallSite Entry Program Finish After Call Need Preserved Memory.
  assert (Small:(abiNeed t<=size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Small) as Geometry.
  pose proof (abi_layout_correct t base size ip (List.length input) pp (List.length pins) Check Geometry) as OldLayout.
  pose proof (driver_preserved_stack _ _ _ _ _ _ Preserved) as Stack.
  pose proof (driver_second_call t base size ip pp sp input pins target original d
    (addrOf h (Datatypes.S (site+4))) Check Call Need
    (driver_preserved_ownership _ _ _ _ _ _ Preserved) Stack
    (driver_preserved_base _ _ _ _ _ _ Preserved)) as SecondCall.
  pose proof (driver_second_heap t base size ip pp sp input pins target original d
    (addrOf h (Datatypes.S (site+4))) m Check Call Need OldLayout Memory Stack) as SecondMemory.
  eapply (@driver_next_correct d program h site d); [exact Code|reflexivity|]; intros prepared ->.
  change (Eventually (hostExecutable h)
    (ReturnedAt (seqLayout t base out hdrf ctlf hw) sp original target
      (driverSecondRun t p entry mode plo phi out hdrf ctlf hw m d))
    (State (driverNextState d) (addrOf h (site+4)))).
  assert (Owned:exists old,load 8 (dmem (driverNextState d)) (callSP (driverNextState d))=Some old).
  { rewrite driver_next_memory,(driver_second_call_address d sp Stack).
    eapply ownership_load; [exact (driver_preserved_ownership _ _ _ _ _ _ Preserved)|].
    exists (U target); exact (call_return Call). }
  destruct Owned as [old Owned]; eapply ev_call; [eapply segment_instruction; exact CallSite|exact Owned|].
  change (Eventually (hostExecutable h)
    (ReturnedAt (seqLayout t base out hdrf ctlf hw) sp original target
      (driverSecondRun t p entry mode plo phi out hdrf ctlf hw m d))
    (State (driverSecondState d (addrOf h (Datatypes.S (site+4)))) (labels (hostExecutable h) "ca_check_seq"))).
  assert (Run:Eventually (hostExecutable h)
    (ReturnedWith (seqLayout t base out hdrf ctlf hw) sp
      (driverSecondState d (addrOf h (Datatypes.S (site+4)))) (addrOf h (Datatypes.S (site+4)))
      (driverSecondRun t p entry mode plo phi out hdrf ctlf hw m d)
      (MemoryOn (DriverSavedMask t base) (dmem (driverSecondState d (addrOf h (Datatypes.S (site+4)))))))
    (State (driverSecondState d (addrOf h (Datatypes.S (site+4)))) (labels (hostExecutable h) "ca_check_seq"))).
  { pose proof (@seq_driver_frame_correct program h t p entry fd entrySite programSite base size ip (List.length input)
      pp (List.length pins) sp (addrOf h (Datatypes.S (site+4)))
      (driverSecondState d (addrOf h (Datatypes.S (site+4)))) mode plo phi out hdrf ctlf hw m
      Check Params WF Lookup Arity Minimum Mode Lo Hi Entry Program SecondCall SecondMemory Need) as Execute.
    rewrite !driver_second_register in Execute by discriminate.
    destruct (driver_next_range d) as [Lower Upper]; rewrite Lower,Upper in Execute; exact Execute. }
  eapply eventually_trans; [exact Run|].
  intros [after location] [[At Return] Mask]; cbn [pc machine] in At,Return,Mask; subst location.
  rewrite After; eapply driver_finish_preserved.
  - exact Call.
  - apply seq_layout_correct; [exact Check|exact Params|pose proof (call_region_fit Call); lia].
  - eapply driver_seq_return_word; [exact Check|exact Params|exact SecondCall].
  - eapply driver_second_preserved; [exact Call|exact Need|exact Preserved|exact Return|exact Mask].
  - exact (returned_outcome Return).
  - exact Finish.
Qed.
Print Assumptions driver_second_execution.
End AguaLDriverSecondExecution.
