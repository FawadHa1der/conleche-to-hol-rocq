(** The literal whole worker-loop call relation derives its execution in
    the common extended runtime, including nextReady suspension/resumption
    and each actual timed installer. This proves completed-run safety; no
    termination, scheduler fairness or body-result certificate is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelReadWorkerProgram SourceParallelReadWorkerSelection
 SourceParallelReadTimingHistory SourceParallelReadCalls SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeReadMachine SourcePromiseRecordCall SourceSchedulerWorkerControl SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadWorkerHistory.
Definition Value:=SourceParallelReadWorkerProgram.Value.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner lane:nat).
Lemma claim_actual key before after answer:
 SourceParallelReadWorkerProgram.Claim mode fuel pins ds hash parts base gate jobs owner key before after answer->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[Call Frame].
 pose proof(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)as Actual.
 destruct(SourceParallelCallerMachine.lift Value mode fuel pins ds hash parts base gate jobs _ _ Actual before eq_refl)as[visits Run].
 exists visits;rewrite Frame;apply(SourceParallelRuntimeReadMachine.included Value mode fuel pins ds hash parts base gate jobs).
 exact(SourceParallelRuntimeMachine.included Value mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Theorem actual timing cont low high before events after final finalLow finalHigh:
 SourceParallelReadWorkerProgram.Run mode fuel pins ds hash parts base gate jobs owner lane timing cont low high before events after final finalLow finalHigh->
 forall stride programs prefix,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial Value ds hash base gate jobs stride programs)prefix before->exists visits,
 SourceParallelRuntimeReadMachine.Trace Value mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intro Run;induction Run as[
 timing cont low high before outLow outHigh after search Select|
 timing cont low high before key outLow outHigh selected search claimed events after final finalLow finalHigh Select Claim Rest IH|
 timing cont low high before key outLow outHigh selected search claimed completed nextTiming packet next events after final finalLow finalHigh Select Claim Timed Rest IH];intros stride programs prefix Prefix.
 - exact(SourceParallelReadWorkerSelection.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select).
 - destruct(SourceParallelReadWorkerSelection.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select)as[first First].
   destruct(claim_actual key selected claimed false Claim)as[second Second].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as[taken Taken].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Taken)as[joined Initialized].
   destruct(IH stride programs joined Initialized)as[last Last].
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Taken _ _ Last).
 - destruct(SourceParallelReadWorkerSelection.actual Value ds hash base gate jobs owner mode fuel pins parts _ _ _ _ _ _ _ _ _ Select)as[first First].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ First)as[selectedPrefix SelectedPrefix].
   destruct(claim_actual key selected claimed true Claim)as[second Second].
   destruct(SourceParallelReadTimingHistory.actual mode fuel pins ds hash parts base gate jobs owner lane key stride programs selectedPrefix selected claimed timing completed nextTiming packet next SelectedPrefix(proj1 Claim)Timed)as[third Third].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ First _ _ Second)as[taken Taken].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Taken _ _ Third)as[installed Installed].
   destruct(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Prefix _ _ Installed)as[joined Initialized].
   destruct(IH stride programs joined Initialized)as[last Last].
   exact(SourceParallelReadCalls.append Value mode fuel pins ds hash parts base gate jobs _ _ _ Installed _ _ Last).
Qed.
End Program.
End SourceParallelReadWorkerHistory.
Print Assumptions SourceParallelReadWorkerHistory.actual.
