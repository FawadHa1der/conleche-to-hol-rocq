(** Literal state[k].set(done q): invoke the actual swap, permit foreign
    caller instructions and real ticks, then consume its actual reply.
    The publication argument is the worker's reached ready packet. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerForeign SourcePromiseCallerReady
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourcePromiseFineRecordAction SourceParallelInstallBody
 SourceInstallCallerControl SourceInstallPublicationControl SourceTypedRefProtocol SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorPacketOrigin SourcePromiseClaimAcquired SourcePromiseFineHistory ExportRoundsSet.
Unset Implicit Arguments.
Module SourcePromisePublishCall.
Inductive Control:=Begin|Waiting|Done.
Record State:=state{machine:SourcePromiseCallerScheduler.State;control:Control}.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat)(packet:SourceParallelInstallBody.Packet).
Inductive Step:State->State->Prop:=
 |missing:forall s,nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=None->Step(state s Begin)(state s Done)
 |invoke:forall s cell next event scheduler,SourcePromiseCallerScheduler.pending s owner=None->
   SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner=SourcePromiseFinePhase.Ready key packet->
   nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->SourcePromiseFineRecordAction.run(SourcePromiseFineRecordAction.Publish owner packet)cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key next->
   Step(state s Begin)(state(SourcePromiseCallerScheduler.recorded s(SourcePromiseFineRecordAction.Publish owner packet)scheduler
    (SourceInstallCallerControl.replace(SourcePromiseCallerScheduler.pending s)owner(Some key)))Waiting)
 |interleave:forall s out,SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs owner s out->Step(state s Waiting)(state out Waiting)
 |returned:forall s cell old,SourcePromiseCallerScheduler.pending s owner=Some key->nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key=Some cell->
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)owner=SourceTypedRefProtocol.Returned(inl old)->
   Step(state s Waiting)(state(SourcePromiseCallerScheduler.resumed s owner)Done).
Theorem projected before after:Step before after->machine after=machine before \/
 SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;destruct Run as[s Missing|s cell next event scheduler Free Ready At Call Physical Records|
 s out Foreign|s cell old Pending At Reply].
 - left;reflexivity.
 - right;eapply SourcePromiseCallerScheduler.invoke;[reflexivity|exact Free|exact At|exact Ready|exact Call|exact Physical|exact Records].
 - right;eapply SourcePromiseCallerForeign.actual;exact Foreign.
 - right;eapply SourcePromiseCallerScheduler.returned;[exact Pending|exact At|exact Reply].
Qed.
Inductive Runs:State->State->Prop:=done:forall s,Runs s s|more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem actual before after:Runs before after->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(machine before)(machine after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];[constructor|].
 destruct(projected s mid First)as[Same|Actual];[rewrite<-Same;exact IH|eapply SourcePromiseCallerScheduler.more;[exact Actual|exact IH]].
Qed.
Definition Free s:=match control s with Waiting=>True|_=>SourcePromiseCallerScheduler.pending(machine s)owner=None end.
Theorem free_step before after:Step before after->Free before->Free after.
Proof.
 intro Run;destruct Run;intro Before;try exact I;[exact Before|apply SourceInstallCallerControl.same].
Qed.
Theorem free_history before after:Runs before after->Free before->Free after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply free_step;eassumption]. Qed.
Theorem resumed before after:Runs(state before Begin)(state after Done)->SourcePromiseCallerScheduler.pending before owner=None->SourcePromiseCallerScheduler.pending after owner=None.
Proof. intros Run Before;exact(free_history _ _ Run Before). Qed.
Theorem packet_exact before after final:
 0<parts->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)owner=SourcePromiseFinePhase.Ready key packet->
 Runs(state before Begin)(state after Done)->SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs after final->
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared final)))key.
Proof.
 intros Parts Prefix Ready Call Later.
 eapply SourcePromiseCallerReady.exact;[exact Parts|exact Prefix| |exact Ready].
 eapply SourcePromiseClaimAcquired.append;[exact(actual _ _ Call)|exact Later].
Qed.
End Program.
End SourcePromisePublishCall.
