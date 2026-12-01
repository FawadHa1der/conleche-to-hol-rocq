(** Caller endpoints observed along one global execution obtain their
    initialized record histories from that execution. Endpoint matching
    is explicit; the full scheduler-to-global-step projection remains
    a separate refinement obligation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseGlobalExecution SourcePromiseGlobalTrace
 SourcePromiseCallerFoundation SourcePromiseCommitAcquire SourceParallelWaitIteration
 SourceParallelInstallBody SourceSchedulerQueueActorPacketOrigin SourcePromiseWorkerPhase.
Unset Implicit Arguments.
Module SourcePromiseGlobalCaller.
Module G:=SourcePromiseGlobalExecution.
Definition Matches endpoint s:=G.promises endpoint=SourceParallelInstallBody.promises s /\
 G.records endpoint=SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet
 (SourceParallelInstallBody.scheduler s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceParallelInstallBody.Packet.
Inductive Returned(visits:list G.State)key packet:Prop:=
 |acquired:forall selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter endpoint,
 SourcePromiseCommitAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket s liveBefore selfBefore countersBefore
 t0 ts te t1 out liveAfter selfAfter countersAfter(SourcePromiseCommitAcquire.Available packet)->
 In endpoint visits->Matches endpoint out->Returned visits key packet
 |waited:forall who s countersBefore t0 t1 out countersAfter endpoint,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1 out countersAfter
 (SourceParallelWaitIteration.Returned packet)->In endpoint visits->Matches endpoint out->Returned visits key packet.
Theorem caller n visits final key packet:G.Trace mode fuel pins ds hash parts(G.initial n)visits final->
 Returned visits key packet->SourcePromiseCallerFoundation.Returned mode fuel pins ds hash parts base gate jobs
 (G.promises final)key packet.
Proof.
 intros Run Actual;destruct Actual as[selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 out liveAfter selfAfter countersAfter
 endpoint Call Member[Promises Records]|who s countersBefore t0 t1 out countersAfter endpoint Call Member[Promises Records]].
 - destruct(SourcePromiseGlobalTrace.record_at mode fuel pins ds hash parts n visits final endpoint Run Member)as[events[History Later]].
   rewrite Records in History;rewrite Promises in Later.
   eapply SourcePromiseCallerFoundation.acquired;[exact Call|exact History|exact Later].
 - destruct(SourcePromiseGlobalTrace.record_at mode fuel pins ds hash parts n visits final endpoint Run Member)as[events[History Later]].
   rewrite Records in History;eapply SourcePromiseCallerFoundation.waited;[exact Call|exact History].
Qed.
Definition Delivered visits(packets:list(option Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ Returned visits key packet.
Theorem delivered n visits final packets:G.Trace mode fuel pins ds hash parts(G.initial n)visits final->
 Delivered visits packets->SourcePromiseCallerFoundation.Delivered mode fuel pins ds hash parts base gate jobs(G.promises final)packets.
Proof.
 intros Run Calls key Inside;destruct(Calls key Inside)as[packet[At Actual]].
 exists packet;split;[exact At|eapply caller;[exact Run|exact Actual]].
Qed.
End Program.
End SourcePromiseGlobalCaller.
