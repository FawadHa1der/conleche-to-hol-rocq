(** Literal caller returns use the concrete body of a visited shared
    execution state. Their endpoint match and record histories are now
    derived; control-order embedding of complete calls remains separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseSchedulerExecution SourcePromiseSchedulerTrace
 SourcePromiseGlobalCaller SourcePromiseCommitAcquire SourceParallelWaitIteration SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseSchedulerCaller.
Module S:=SourcePromiseSchedulerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Packet:=SourceParallelInstallBody.Packet.
Inductive Returned(visits:list S.State)key packet:Prop:=
 |acquired:forall selfPacket s liveBefore selfBefore countersBefore t0 ts te t1 endpoint liveAfter selfAfter countersAfter,
 SourcePromiseCommitAcquire.Call mode fuel pins ds hash parts base gate jobs key selfPacket s liveBefore selfBefore countersBefore
 t0 ts te t1(S.body endpoint)liveAfter selfAfter countersAfter(SourcePromiseCommitAcquire.Available packet)->
 In endpoint visits->Returned visits key packet
 |waited:forall who s countersBefore t0 t1 endpoint countersAfter,
 SourceParallelWaitIteration.Call ds hash base gate jobs who key s countersBefore t0 t1(S.body endpoint)countersAfter
 (SourceParallelWaitIteration.Returned packet)->In endpoint visits->Returned visits key packet.
Theorem caller visits actual key packet:
 (forall endpoint,In endpoint visits->In(S.project endpoint)actual)->Returned visits key packet->
 SourcePromiseGlobalCaller.Returned mode fuel pins ds hash parts base gate jobs actual key packet.
Proof.
 intros Visits Call;destruct Call.
 - eapply SourcePromiseGlobalCaller.acquired;[exact H|apply Visits;exact H0|split;reflexivity].
 - eapply SourcePromiseGlobalCaller.waited;[exact H|apply Visits;exact H0|split;reflexivity].
Qed.
Definition Delivered visits(packets:list(option Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ Returned visits key packet.
Theorem delivered visits actual packets:
 (forall endpoint,In endpoint visits->In(S.project endpoint)actual)->Delivered visits packets->
 SourcePromiseGlobalCaller.Delivered mode fuel pins ds hash parts base gate jobs actual packets.
Proof.
 intros Visits Calls key Inside;destruct(Calls key Inside)as[packet[At Call]].
 exists packet;split;[exact At|eapply caller;[exact Visits|exact Call]].
Qed.
End Program.
End SourcePromiseSchedulerCaller.
