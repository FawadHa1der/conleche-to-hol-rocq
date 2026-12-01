(** Actual shared scheduler and commit-wait primitives interleave with
    residual worker evaluation. Record commands are the real reference
    operations, and the publication argument is the worker's ready value.
    This effect layer still requires the enclosing source loop to choose
    the commands in its literal control order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourcePromiseFineRecordAction
 SourceParallelInstallBody SourceParallelWorkerInitial SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceInstallPublicationControl
 SourceTypedRefHistory SourceSchedulerMutex ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineSchedulerExecution.
Module G:=SourcePromiseFineGlobalExecution.
Module W:=SourcePromiseFinePhase.
Module R:=SourcePromiseFineRecordAction.
Module B:=SourceParallelInstallBody.
Record State:=state{body:B.State;workers:nat->W.Phase}.
Definition records s:=SourceSchedulerQueueActorPacketOrigin.records B.Packet(B.scheduler(body s)).
Definition project s:=G.state(B.promises(body s))(workers s)(records s).
Definition working s owner out phase:=state(B.mkState out(B.scheduler(body s))(B.waiting(body s))(B.mutex(body s)))
 (G.replace(workers s)owner phase).
Definition recorded s action scheduler:=state(B.mkState(B.promises(body s))scheduler(B.waiting(body s))(B.mutex(body s)))
 (R.after(workers s)action).
Definition scheduled s scheduler:=state(B.mkState(B.promises(body s))scheduler(B.waiting(body s))(B.mutex(body s)))(workers s).
Definition waiting s out:=state(B.mkState(B.promises(body s))(B.scheduler(body s))out(B.mutex(body s)))(workers s).
Definition locked s out:=state(B.mkState(B.promises(body s))(B.scheduler(body s))(B.waiting(body s))out)(workers s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition initial:=state(SourceParallelWorkerInitial.initial ds hash base gate jobs)(fun _=>W.Idle).
Inductive Step:State->State->Prop:=
 |worker:forall s owner out phase,W.Step mode fuel pins ds hash parts owner(B.promises(body s))(workers s owner)out phase->
   Step s(working s owner out phase)
 |record:forall s key cell action next event scheduler,
   nth_error(records s)key=Some cell->R.Allowed(workers s)key action->R.run action cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(body s))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(records s)key next->
   Step s(recorded s action scheduler)
 |ambient:forall s scheduler,
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(body s))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=records s->Step s(scheduled s scheduler)
 |wait_cell:forall s out event,SourceTypedRefHistory.Step nat unit(B.waiting(body s))event out->Step s(waiting s out)
 |commit_mutex:forall s out,SourceSchedulerMutex.Step(B.mutex(body s))out->Step s(locked s out).
Inductive Trace:State->list State->State->Prop:=
 |done:forall s,Trace s[s]s
 |more:forall s mid visits out,Step s mid->Trace mid visits out->Trace s(s::visits)out.
End Program.
End SourcePromiseFineSchedulerExecution.
