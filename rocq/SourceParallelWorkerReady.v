(** Worker readiness joins the installer call resources with the actual
    cursor and stop-reference conditions. Installation changes neither
    cursor nor stop, so these conditions propagate to the next Choose;
    they are not reintroduced as fresh assumptions on every iteration. *)
From ConLeche Require Import Syntax SourceParallelInstallBody
 SourceSchedulerQueueActorCursorClaim SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorEntry
 SourceSchedulerStopReference SourceSchedulerStopProgress SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceParallelWorkerReady.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Ready who s stop:=SourceParallelInstallBody.Resources ds hash base gate jobs who s /\
 SourceSchedulerQueueActorCursorClaim.Available SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerStopReference.Safe stop /\ (exists value,SourceTypedRefProtocol.Good value stop) /\ SourceSchedulerStopProgress.Available who stop.
Theorem cursor_frame who s out stop:Ready who s stop->SourceParallelInstallBody.Resources ds hash base gate jobs who out->
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s)->Ready who out stop.
Proof.
 intros[Before[Available Rest]]After Cursor;split;[exact After|split;[|exact Rest]].
 unfold SourceSchedulerQueueActorCursorClaim.Available,SourceSchedulerQueueActorCursorTicks.reference in *;rewrite Cursor;exact Available.
Qed.
End Program.
End SourceParallelWorkerReady.
Print Assumptions SourceParallelWorkerReady.cursor_frame.
