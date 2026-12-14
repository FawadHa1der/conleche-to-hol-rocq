(** Rejection at the allocation guard or in the setup stub returns to
    the original caller. In ProgramOutcome the OutOfFuel tag forces
    RDX = 1 because its OutcomeRel is False. This tag encodes the ABI
    decline status and makes no assertion about an AguaL.run result. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout AguaL AguaLTable
  AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout
  AguaLCompilerOutcome AguaLTrampolineExit AguaLTrampolineExitFrame AguaLAbiLayout AguaLAbiCall AguaLAbiStub AguaLAbiInitialHeap
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiSequential AguaLAbiSequentialExecute
  AguaLDriverEntry AguaLDriverFirstState AguaLDriverFirstReturned AguaLDriverRejectedEntry AguaLDriverBranches
  AguaLDriverNextState AguaLDriverFinish AguaLDriverSource AguaLDriverAfterFirst
  AguaLDriverGuard AguaLDriverGuardExecution AguaLDriverDecline AguaLDriverGuardReturned.
Import ListNotations X64Words X64 X64Parse X64Layout AguaLTable
  AguaLCompileProgram AguaLCompilerWF AguaLMinimumTableCheck AguaLPhysicalLayout
  AguaLCompilerOutcome AguaLTrampolineExit AguaLTrampolineExitFrame AguaLAbiLayout AguaLAbiCall AguaLAbiStub AguaLAbiInitialHeap
  AguaLAbiModeCode AguaLAbiGlobalCell AguaLAbiSequential AguaLAbiSequentialExecute
  AguaLDriverEntry AguaLDriverFirstState AguaLDriverFirstReturned AguaLDriverRejectedEntry AguaLDriverBranches
  AguaLDriverNextState AguaLDriverFinish AguaLDriverSource AguaLDriverAfterFirst
  AguaLDriverGuard AguaLDriverGuardExecution AguaLDriverDecline AguaLDriverGuardReturned.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLDriverRejectedProgram.
Local Opaque Nat.pow abiSlot abiNeed abiFuelM driverFirstState.
Theorem driver_rejected_program program (h:Host program) t p entry fd site declineSite finishSite
    firstEntrySite setupSite secondEntrySite programSite declineLabel doneLabel firstLabel
    base size ip pp sp input pins target original mode plo phi out hdrf ctlf hw :
  abiTabOk t=true -> abiIO t=true -> seqParamsOk t out hdrf ctlf hw=true -> programWF t p=true ->
  AguaL.lookup p entry=Some fd -> AguaL.nparams fd=0%nat -> minimumTableCheck t=true -> (0<nres t)%nat ->
  (mode<ng t)%nat -> (plo<ng t)%nat -> (phi<ng t)%nat ->
  Segment program site (driverGuardCode (address (drvNeed t)) declineLabel) ->
  Segment program (site+3) (driverEntryCode (address (abiNeed t))) ->
  Segment program (site+3+7) [Instruction (Call firstLabel)] ->
  Segment program (Datatypes.S (site+3+7)) (driverStatusCode doneLabel) ->
  Segment program (Datatypes.S (site+3+7)+2) (driverMarkerCode doneLabel) ->
  Segment program (Datatypes.S (site+3+7)+5) driverNextCode ->
  Segment program (Datatypes.S (site+3+7)+5+4) [Instruction (Call "ca_check_seq")] ->
  Segment program firstEntrySite (modeCode firstLabel (address (abiNeed t)) (abiGlobalOffset t mode) (W 3)) ->
  Segment program setupSite (abiStub t) ->
  Segment program secondEntrySite (seqEntryCode t base mode plo phi out hdrf ctlf hw) ->
  Segment program programSite (compileProgram t p entry) ->
  Segment program finishSite (driverFinishCode (address (abiNeed t))) -> Segment program declineSite driverDeclineCode ->
  labels (hostExecutable h) declineLabel=addrOf h declineSite -> labels (hostExecutable h) doneLabel=addrOf h finishSite ->
  addrOf h (Datatypes.S (Datatypes.S (site+3+7)+5+4))=addrOf h finishSite ->
  AbiCall base size ip pp sp input pins target original ->
  ~ ((drvNeed t<=size)%nat /\ (Z.of_nat (List.length input)<halfModulus)%Z /\
     (Z.of_nat (List.length pins)<halfModulus)%Z) ->
  Eventually (hostExecutable h)
    (ReturnedAt (abiLayout t base ip (List.length input) pp (List.length pins)) sp original target
      (AguaL.Error AguaL.OutOfFuel)) (State original (addrOf h site)).
Proof.
  intros Check IO Params WF Lookup Arity Minimum Results Mode Lo Hi Guard Save CallSite Status Marker Next SecondCall
    FirstEntry Setup SecondEntry Program Finish Decline DeclineLabel DoneLabel After Call Rejected.
  eapply driver_guard_execution; [exact Check|exact Call|exact Guard|exact Decline|exact DeclineLabel|].
  intro Need.
  pose proof (driver_guard_call (address (drvNeed t)) base size ip pp sp input pins target original Call) as GuardedCall.
  eapply eventually_weaken.
  - intros final Return. eapply driver_guard_returned with (need:=address (drvNeed t)). exact Return.
  - eapply (@driver_rejected_entry program h t firstLabel mode (W 3) (site+3) firstEntrySite setupSite
      base size ip pp sp input pins target (driverGuardState (address (drvNeed t)) original)).
    + exact Check.
    + exact Mode.
    + exact Save.
    + exact CallSite.
    + exact FirstEntry.
    + exact Setup.
    + exact GuardedCall.
    + exact Need.
    + intro Bounds. apply Rejected. exact (conj Need Bounds).
    + intros [d location] [[PC Return] Mask]. cbn [pc machine] in PC,Return,Mask. subst location.
      assert (Preserved:DriverPreserved t base sp (driverGuardState (address (drvNeed t)) original) target d).
      { eapply driver_first_preserved; [exact GuardedCall|exact Need|exact Return|exact Mask]. }
      pose proof (@driver_after_first program h t p entry fd (Datatypes.S (site+3+7)) finishSite secondEntrySite
        programSite doneLabel base size ip pp sp input pins target (driverGuardState (address (drvNeed t)) original)
        d mode plo phi out hdrf ctlf hw (AguaL.Error AguaL.OutOfFuel)
        Check Params WF Lookup Arity Minimum Results Mode Lo Hi Status Marker Next SecondCall SecondEntry Program Finish
        DoneLabel After GuardedCall Need Preserved (returned_outcome Return)) as Done.
      cbn [DriverLayout DriverResult] in Done. exact Done.
Qed.
Print Assumptions driver_rejected_program.
End AguaLDriverRejectedProgram.
