(** Complete driver control after phase A: both early-done branches run
    the real finish block, and the marked branch runs phase B and returns.
    The final result and physical layout follow the source marker protocol. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Frames AguaL AguaLTable
  AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions
  AguaLExternalMemoryFrame AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiCall
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialLayout AguaLAbiSequentialExecute AguaLAbiSequentialRegions
  AguaLDriverCallerWord AguaLDriverFirstReturned AguaLDriverBranches AguaLDriverBranchFrame AguaLDriverBranchExecution
  AguaLDriverNextState AguaLDriverFinish AguaLDriverFinishPreserved AguaLDriverSecondExecution AguaLDriverSource.
Import ListNotations X64Words X64 X64Parse X64Layout X64Frames AguaLTable
  AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalRegions
  AguaLExternalMemoryFrame AguaLCompilerOutcome AguaLTrampolineExit AguaLAbiLayout AguaLAbiLayoutOk AguaLAbiCall
  AguaLAbiSequential AguaLAbiSequentialCall AguaLAbiSequentialLayout AguaLAbiSequentialExecute AguaLAbiSequentialRegions
  AguaLDriverCallerWord AguaLDriverFirstReturned AguaLDriverBranches AguaLDriverBranchFrame AguaLDriverBranchExecution
  AguaLDriverNextState AguaLDriverFinish AguaLDriverFinishPreserved AguaLDriverSecondExecution AguaLDriverSource.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLDriverAfterFirst.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM.
Definition driverSecondSource p entry mode plo phi out hdrf ctlf hw hi m :=
  AguaL.run p abiFuelM entry [] (seqMem m mode plo phi out hdrf ctlf hw (W 0) hi).
Theorem driver_after_first program (h:Host program) t p entry fd site finishSite entrySite programSite doneLabel
    base size ip pp sp input pins target original d mode plo phi out hdrf ctlf hw first :
  abiTabOk t=true -> seqParamsOk t out hdrf ctlf hw=true -> programWF t p=true ->
  AguaL.lookup p entry=Some fd -> AguaL.nparams fd=0%nat -> minimumTableCheck t=true -> (0<nres t)%nat ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  Segment program site (driverStatusCode doneLabel) -> Segment program (site+2) (driverMarkerCode doneLabel) ->
  Segment program (site+5) driverNextCode -> Segment program (site+5+4) [Instruction (Call "ca_check_seq")] ->
  Segment program entrySite (seqEntryCode t base mode plo phi out hdrf ctlf hw) ->
  Segment program programSite (compileProgram t p entry) ->
  Segment program finishSite (driverFinishCode (address (abiNeed t))) ->
  labels (hostExecutable h) doneLabel=addrOf h finishSite -> addrOf h (Datatypes.S (site+5+4))=addrOf h finishSite ->
  AbiCall base size ip pp sp input pins target original -> (drvNeed t<=size)%nat ->
  DriverPreserved t base sp original target d ->
  ProgramOutcome (abiLayout t base ip (List.length input) pp (List.length pins)) first d ->
  Eventually (hostExecutable h)
    (ReturnedAt (DriverLayout (abiLayout t base ip (List.length input) pp (List.length pins))
      (seqLayout t base out hdrf ctlf hw) first) sp original target
      (DriverResult first (driverSecondSource p entry mode plo phi out hdrf ctlf hw))) (State d (addrOf h site)).
Proof.
  intros Check Params WF Lookup Arity Minimum Results Mode Lo Hi StatusCode MarkerCode NextCode CallSite Entry Program Finish
    DoneLabel After Call Need Preserved Outcome.
  assert (Small:(abiNeed t<=size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (abi_call_geometry t _ _ _ _ _ _ _ _ _ Call Small) as Geometry.
  assert (OldLayout:LayoutOk (abiLayout t base ip (List.length input) pp (List.length pins)))
    by (apply (abi_layout_correct t base size ip (List.length input) pp (List.length pins) Check Geometry)).
  assert (NewLayout:LayoutOk (seqLayout t base out hdrf ctlf hw)).
  { apply seq_layout_correct; [exact Check|exact Params|pose proof (call_region_fit Call); lia]. }
  assert (OldSafe:HeapDisjointAddresses (abiLayout t base ip (List.length input) pp (List.length pins)) (region (address sp) 8)).
  { eapply driver_abi_return_word; eassumption. }
  assert (NewSafe:HeapDisjointAddresses (seqLayout t base out hdrf ctlf hw) (region (address sp) 8)).
  { intros q [j [J ->]]; rewrite coordinate_offset by (pose proof (call_stack_fit Call); lia).
    destruct (call_caller Call (x:=(sp+j)%nat) ltac:(lia)) as [_ [Away _]].
    destruct (seq_region_separation t base size out hdrf ctlf hw (sp+j)
      Check Params Small (call_region_fit Call) Away) as [_ [Arrays Table]]; split; assumption. }
  eapply driver_branch_execution; [exact StatusCode|exact MarkerCode| | |].
  - intro Failed; rewrite DoneLabel; eapply driver_finish_preserved.
    + exact Call.
    + apply driver_layout_cases; assumption.
    + apply driver_layout_cases; assumption.
    + apply driver_status_preserved,Preserved.
    + apply driver_status_outcome; apply driver_failure_outcome; assumption.
    + exact Finish.
  - intros Zero Unmarked.
    destruct (driver_unmarked_source (abiLayout t base ip (List.length input) pp (List.length pins)) (seqLayout t base out hdrf ctlf hw) first
      (driverSecondSource p entry mode plo phi out hdrf ctlf hw) d Results Outcome Zero Unmarked) as [LayoutEq ResultEq].
    rewrite LayoutEq,ResultEq,DoneLabel; eapply driver_finish_preserved.
    + exact Call.
    + exact OldLayout.
    + exact OldSafe.
    + apply driver_marker_preserved,driver_status_preserved,Preserved.
    + apply driver_marker_outcome,driver_status_outcome,Outcome.
    + exact Finish.
  - intros Zero Marked.
    destruct (driver_marked_source (abiLayout t base ip (List.length input) pp (List.length pins)) (seqLayout t base out hdrf ctlf hw) first
      (driverSecondSource p entry mode plo phi out hdrf ctlf hw) d Results Outcome Zero Marked)
      as [vs [m [Run [Memory [LayoutEq ResultEq]]]]].
    rewrite LayoutEq,ResultEq.
    replace (driverSecondSource p entry mode plo phi out hdrf ctlf hw (sub (regs d RAX) (W halfModulus)) m)
      with (driverSecondRun t p entry mode plo phi out hdrf ctlf hw m (driverMarkerState (driverStatusState d)))
      by reflexivity.
    eapply driver_second_execution; try eassumption.
    + apply driver_marker_preserved,driver_status_preserved,Preserved.
Qed.
Print Assumptions driver_after_first.
End AguaLDriverAfterFirst.
