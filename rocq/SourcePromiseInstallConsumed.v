(** A worker consumes exactly the ready head returned by its completed
    installer. This restores reusable resources and preserves the source
    cursor, using the executed worker result rather than a canonical view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallRetained
 SourcePromiseInstallRetained SourcePromiseInstallBody SourcePromiseSharedNoMark SourcePromiseWorkerExecution
 SourceSchedulerQueueActorReleaseReturn SourceSchedulerPublicationRetained SourceSchedulerPublicationReleaseReady
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublish
 SourceInstallPublicationControl SourceSchedulerGlobalState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourcePromiseInstallConsumed.
Definition consume who s:=SourceParallelInstallBody.mkState(SourceParallelInstallBody.promises s)
 (SourceSchedulerQueueActorReleaseReturn.consume SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler s))
 (SourceParallelInstallBody.waiting s)(SourceParallelInstallBody.mutex s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem consumed who key s out packet continuation:
 SourcePromiseInstallBody.Run mode fuel pins ds hash parts base gate jobs who key s out packet continuation->
 SourceParallelInstallRetained.Retained ds hash base gate jobs who continuation out->
 SourcePromiseInstallBody.Run mode fuel pins ds hash parts base gate jobs who key s(consume who out)packet continuation /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who(consume who out) /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler(consume who out))=
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out).
Proof.
 intros Body[Valid[Records[[Counts Actor Phase Buffer Owner]Rest]]].
 destruct(SourceSchedulerQueueActorReleaseReturn.complete SourceParallelInstallBody.Packet hash base gate ds jobs
 (SourceParallelInstallBody.scheduler out)who continuation Valid Actor Buffer)as[Return[Step After]].
 pose proof(SourceSchedulerQueueActorReleaseReturn.frame SourceParallelInstallBody.Packet who(SourceParallelInstallBody.scheduler out))
 as[Empty[SameScheduler[SameReceipts[SameActors Physical]]]].
 split.
 - destruct Body as[published deps replies collected Published Signal Collect Receipts Keys Collected Queue Finished Next].
   eapply SourcePromiseSharedNoMark.body;[exact Published|exact Signal|exact Collect|exact Receipts|exact Keys|exact Collected| | |exact Next].
   + eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Queue|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Step|constructor]].
   + exact Finished.
 - split.
   + split;[exact After|split].
     * exact Records.
     * split;[|exact Rest];constructor.
       -- exact Counts.
       -- exists continuation;exact Actor.
       -- exact Phase.
       -- exact Empty.
       -- exact Owner.
   + reflexivity.
Qed.
Theorem complete who key s checked packet cell:
 SourcePromiseWorkerExecution.Run mode fuel pins ds hash parts(SourceParallelInstallBody.promises s)who key checked packet->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->
 nth_error(SourceSchedulerQueueActorPublish.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key=Some cell->
 SourceInstallPublicationControl.ticket SourceParallelInstallBody.Packet cell=SourceInstallPublicationControl.Held who->
 exists out continuation,SourcePromiseInstallBody.Run mode fuel pins ds hash parts base gate jobs who key s out packet continuation /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\ SourceParallelInstallBody.promises out=checked /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s).
Proof.
 intros Worker Resources At Ticket.
 destruct(SourcePromiseInstallRetained.complete mode fuel pins ds hash parts base gate jobs who key s checked packet cell
 Worker Resources At Ticket)as(out & continuation & Body & Retained & Promises & Cursor).
 destruct(consumed who key s out packet continuation Body Retained)as[Actual[Ready Same]].
 exists(consume who out),continuation;split;[exact Actual|split;[exact Ready|split;[exact Promises|rewrite Same;exact Cursor]]].
Qed.
End Program.
End SourcePromiseInstallConsumed.
