(** The standalone scheduler-count read changes no publication record or
    pending record-call ownership. Its physical invariants are proved from
    the selected read body, including the explicit program-entry boundary. *)
From ConLeche Require Import Syntax SourceSchedulerControlledLockedRead
 SourcePromiseCallerScheduler SourcePromiseCallerAmbient SourcePromiseCallerPhysical
 SourceParallelInstallBody SourceInstallCallerControl SourceSchedulerQueueActorPacketOrigin
 SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourcePromiseCallerLockedRead.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call owner before after value:=exists physical,
 SourceSchedulerControlledLockedRead.Call SourceParallelInstallBody.Packet hash base gate ds jobs owner
 (SourcePromiseCallerPhysical.scheduler before)physical value /\
 after=SourcePromiseCallerAmbient.scheduled before physical.
Theorem records owner before after value:Call owner before after value->
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after)=
 SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before).
Proof.
 intros[physical[Run After]];subst after.
 exact(SourceSchedulerControlledLockedRead.records SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ value Run).
Qed.
Theorem project owner before after value:Call owner before after value->
 SourcePromiseCallerScheduler.project after=SourcePromiseCallerScheduler.project before.
Proof.
 intro Run;pose proof(records owner before after value Run)as Records.
 destruct Run as[physical[Call After]];subst after.
 unfold SourcePromiseCallerScheduler.project;rewrite Records;reflexivity.
Qed.
Theorem pending_valid owner before after value:Call owner before after value->
 SourceInstallCallerControl.Valid SourceParallelInstallBody.Packet(SourcePromiseCallerScheduler.project before)->
 SourceInstallCallerControl.Valid SourceParallelInstallBody.Packet(SourcePromiseCallerScheduler.project after).
Proof. intros Run Valid;rewrite(project owner before after value Run);exact Valid. Qed.
Theorem physical owner before after value:Call owner before after value->
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs before->
 SourcePromiseCallerPhysical.Valid ds hash base gate jobs after.
Proof.
 intros[physical[Run After]]Valid;subst after.
 exact(SourceSchedulerControlledLockedRead.preserved SourceParallelInstallBody.Packet hash base gate ds jobs owner _ _ value Run Valid).
Qed.
End Program.
End SourcePromiseCallerLockedRead.
Print Assumptions SourcePromiseCallerLockedRead.physical.
Print Assumptions SourcePromiseCallerLockedRead.pending_valid.
