(** A completed actual worker execution follows the original workerLoop
    control trace all the way to its returned statistics. Recursive calls
    inherit initialized runtime prefixes derived from the preceding calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadWorkerProgram SourceParallelReadWorkerSelection
 SourceParallelReadWorkerHistory SourceParallelReadTimingHistory SourceParallelReadCalls SourceParallelCallerMachine
 SourceParallelRuntimeReadMachine SourceSchedulerWorkerControl SourceSchedulerWorkerTrace SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadWorkerControl.
Definition Value:=SourceParallelReadWorkerProgram.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner lane:nat).
Theorem control timing cont low high before events after final finalLow finalHigh:
 SourceParallelReadWorkerProgram.Run mode fuel pins ds hash parts base gate jobs owner lane timing cont low high before events after final finalLow finalHigh->
 forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high SourceSchedulerWorkerControl.Choose)events
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats final None finalLow finalHigh SourceSchedulerWorkerControl.Finished).
Proof.
 intro Run;induction Run as[
 timing cont low high before outLow outHigh after search Select|
 timing cont low high before key outLow outHigh selected search claimed events after final finalLow finalHigh Select Claim Rest IH|
 timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next events after final finalLow finalHigh Select Claim Timed Rest IH];intros stride programs prefix Prefix.
 - pose proof(SourceParallelReadWorkerSelection.control Value ds hash base gate jobs owner mode fuel pins parts stride programs prefix _ _ _ _ _ _ _ _ _ timing Prefix Select)as Chosen.
   inversion Select;subst;exact Chosen.
 - pose proof(SourceParallelReadWorkerSelection.control Value ds hash base gate jobs owner mode fuel pins parts stride programs prefix _ _ _ _ _ _ _ _ _ timing Prefix Select)as Chosen.
   destruct(SourceParallelReadWorkerSelection.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select)as[first First].
   destruct(SourceParallelReadWorkerHistory.claim_actual mode fuel pins ds hash parts base gate jobs owner key selected claimed false Claim)as[second Second].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as[taken Taken].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Taken)as[joined Initialized].
   eapply SourceSchedulerWorkerTrace.append;[exact Chosen|].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|exact(IH stride programs joined Initialized)].
 - pose proof(SourceParallelReadWorkerSelection.control Value ds hash base gate jobs owner mode fuel pins parts stride programs prefix _ _ _ _ _ _ _ _ _ timing Prefix Select)as Chosen.
   destruct(SourceParallelReadWorkerSelection.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select)as[first First].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as[selectedPrefix SelectedPrefix].
   destruct(SourceParallelReadWorkerHistory.claim_actual mode fuel pins ds hash parts base gate jobs owner key selected claimed true Claim)as[second Second].
   destruct(SourceParallelReadTimingHistory.actual mode fuel pins ds hash parts base gate jobs owner lane key stride programs selectedPrefix selected claimed timing completed nextTiming packet next SelectedPrefix(proj1 Claim)Timed)as[third Third].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as[taken Taken].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Taken _ _ Third)as[installed Installed].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Installed)as[joined Initialized].
   eapply SourceSchedulerWorkerTrace.append;[exact Chosen|].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|].
   eapply SourceSchedulerWorkerTrace.more;[reflexivity|exact(IH stride programs joined Initialized)].
Qed.
End Program.
End SourceParallelReadWorkerControl.
Print Assumptions SourceParallelReadWorkerControl.control.
