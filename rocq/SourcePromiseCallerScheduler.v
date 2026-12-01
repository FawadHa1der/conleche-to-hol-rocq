(** The shared claimed scheduler with one outstanding record operation
    per source caller. Invocation and returned-value consumption are
    separate instructions; arbitrary physical ticks may interleave.
    Record availability follows from this initialized execution. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseClaimedScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseRecordInvocation SourcePromiseFineRecordAction SourceParallelInstallBody
 SourceInstallCallerControl SourceInstallInvocationTrace SourceInstallPublicationControl
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorRecordReady SourceTypedRefProtocol ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module C:=SourcePromiseClaimedScheduler.
Module R:=SourcePromiseFineRecordAction.
Module I:=SourcePromiseRecordInvocation.
Module K:=SourceInstallCallerControl.
Module B:=SourceParallelInstallBody.
Module P:=SourceTypedRefProtocol.
Record State:=state{shared:S.State;pending:nat->option nat}.
Definition project s:=K.mkState B.Packet(S.records(shared s))(pending s).
Definition resumed s owner:=state(shared s)(K.replace(pending s)owner None).
Definition recorded s action scheduler nextPending:=state(S.recorded(shared s)action scheduler)nextPending.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition initial:=state(S.initial ds hash base gate jobs)(fun _=>None).
Inductive Step:State->State->Prop:=
 |unchanged:forall s out,C.Step mode fuel pins ds hash parts base gate jobs(shared s)out->
   S.records out=S.records(shared s)->Step s(state out(pending s))
 |invoke:forall s owner key cell action next event scheduler,
   I.callers action=[owner]->pending s owner=None->
   nth_error(S.records(shared s))key=Some cell->R.Allowed(S.workers(shared s))key action->
   R.run action cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body(shared s)))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records(shared s))key next->
   Step s(recorded s action scheduler(K.replace(pending s)owner(Some key)))
 |tick:forall s owner key cell next event scheduler,
   nth_error(S.records(shared s))key=Some cell->R.run(R.Tick owner)cell=Some(next,event)->
   SourceSchedulerQueueActorAmbientExecution.Step B.Packet hash base gate ds jobs(B.scheduler(S.body(shared s)))scheduler->
   SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler=
    ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records(shared s))key next->
   Step s(recorded s(R.Tick owner)scheduler(pending s))
 |returned:forall s owner key cell reply,pending s owner=Some key->nth_error(S.records(shared s))key=Some cell->
   P.threads(SourceInstallPublicationControl.reference B.Packet cell)owner=P.Returned reply->Step s(resumed s owner).
Theorem projected before after:Step before after->
 shared after=shared before \/ C.Step mode fuel pins ds hash parts base gate jobs(shared before)(shared after).
Proof.
 intro Run;destruct Run.
 - right;exact H.
 - right;eapply C.record;eassumption.
 - right;eapply C.record;[exact H|exact I|exact H0|exact H1|exact H2].
 - left;reflexivity.
Qed.
Theorem valid_step before after:Step before after->K.Valid B.Packet(project before)->K.Valid B.Packet(project after).
Proof.
 intro Run;destruct Run as[s out Actual Records|
 s owner key cell action next event scheduler Calls Free At Allowed Call Actual Records|
 s owner key cell next event scheduler At Call Actual Records|
 s owner key cell reply Pending At Reply];intro Before.
 - unfold project;cbn[shared pending];rewrite Records;exact Before.
 - change(K.Valid B.Packet(K.mkState B.Packet(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)
    (K.replace(pending s)owner(Some key))));rewrite Records.
   eapply(K.invoked B.Packet(project s)owner key event
    (ExportRoundsSet.set(SourceInstallPublicationControl.State B.Packet)(S.records(shared s))key next));[exact Before|exact Free|].
   eapply SourceInstallInvocationTrace.indexed;[exact At|].
   rewrite<-Calls;apply I.actual;exact Call.
 - change(K.Valid B.Packet(K.mkState B.Packet(SourceSchedulerQueueActorPacketOrigin.records B.Packet scheduler)(pending s)));rewrite Records.
   eapply(K.one B.Packet(project s));[eapply K.tick|exact Before].
   eapply SourceInstallInvocationTrace.indexed;[exact At|exact(I.actual(R.Tick owner)cell next event Call)].
 - eapply(K.one B.Packet(project s));[eapply K.returned;[exact Pending|exact At|exact Reply]|exact Before].
Qed.
Inductive Runs:State->State->Prop:=
 |done:forall s,Runs s s
 |more:forall s mid out,Step s mid->Runs mid out->Runs s out.
Theorem history before after:Runs before after->K.Valid B.Packet(project before)->K.Valid B.Packet(project after).
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply valid_step;eassumption]. Qed.
Theorem actual before after:Runs before after->exists visits,
 C.Trace mode fuel pins ds hash parts base gate jobs(shared before)visits(shared after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest[visits Tail]].
 - exists[shared s];constructor.
 - destruct(projected s mid First)as[Equal|Actual].
   + exists visits;rewrite<-Equal;exact Tail.
   + exists(shared s::visits);eapply C.more;[exact Actual|exact Tail].
Qed.
Theorem initialized:K.Valid B.Packet(project initial).
Proof. apply K.initialized. Qed.
Theorem available out owner:Runs initial out->pending out owner=None->
 SourceSchedulerQueueActorRecordReady.ArrayReady B.Packet owner(S.records(shared out)).
Proof.
 intros Run Free;pose proof(history initial out Run initialized)as Valid.
 intros key cell At;apply(Valid owner key cell At);change(pending out owner<>Some key);rewrite Free;discriminate.
Qed.
End Program.
End SourcePromiseCallerScheduler.
