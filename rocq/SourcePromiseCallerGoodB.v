(** Literal goodB evaluation continues in the same caller execution.
    The reached ready packet, held ticket and publication availability
    follow from that execution, including actual foreign calls. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerForeign SourcePromiseGoodBInstruction
 SourcePromiseClaimedScheduler SourcePromiseClaimedPhase SourcePromiseWorkerOwnership SourcePromiseCallerReady
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourceParallelInstallBody SourcePromiseClaimAcquired
 SourcePromiseFineHistory SourceSchedulerQueueActorRecordReady.
Unset Implicit Arguments.
Module SourcePromiseCallerGoodB.
Definition local s owner phase:=SourcePromiseCallerScheduler.state
 (SourcePromiseFineSchedulerExecution.working(SourcePromiseCallerScheduler.shared s)owner(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))phase)(SourcePromiseCallerScheduler.pending s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(result:SourcePromiseFinePhase.Result).
Inductive Runs:SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |done:forall s,Runs s s
 |foreign:forall s mid out,SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs owner s mid->Runs mid out->Runs s out
 |query:forall s phase out,
   SourcePromiseGoodBInstruction.Step key result(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner)phase->
   Runs(local s owner phase)out->Runs s out.
Theorem actual before after:Runs before after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH|s phase out Query Rest IH].
 - constructor.
 - eapply SourcePromiseCallerScheduler.more;[eapply SourcePromiseCallerForeign.actual;exact First|exact IH].
 - eapply SourcePromiseCallerScheduler.more;[apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.worker;eapply SourcePromiseGoodBInstruction.claimed;exact Query|reflexivity]|exact IH].
Qed.
Theorem pending before after:Runs before after->SourcePromiseCallerScheduler.pending after owner=SourcePromiseCallerScheduler.pending before owner.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH|s phase out Query Rest IH];[reflexivity| |exact IH].
 rewrite IH;eapply SourcePromiseCallerForeign.pending;exact First.
Qed.
Theorem ready before after packet:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseCallerScheduler.pending before owner=None->Runs before after->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)owner=SourcePromiseFinePhase.Ready key packet->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after /\
 SourcePromiseCallerScheduler.pending after owner=None /\ SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))owner key /\
 SourceSchedulerQueueActorRecordReady.ArrayReady SourceParallelInstallBody.Packet owner(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared after)))key.
Proof.
 intros Parts Prefix Free Run Ready.
 assert(Actual:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)after).
 { eapply SourcePromiseClaimAcquired.append;[exact Prefix|eapply actual;exact Run]. }
 assert(Available:SourcePromiseCallerScheduler.pending after owner=None)by(rewrite(pending before after Run);exact Free).
 split;[exact Actual|split;[exact Available|split]].
 - apply(SourcePromiseWorkerOwnership.caller mode fuel pins ds hash parts base gate jobs after Actual owner key).
   rewrite Ready;reflexivity.
 - split;[eapply SourcePromiseCallerScheduler.available;[exact Actual|exact Available]|].
   eapply SourcePromiseCallerReady.exact;[exact Parts|exact Actual|constructor|exact Ready].
Qed.
End Program.
End SourcePromiseCallerGoodB.
