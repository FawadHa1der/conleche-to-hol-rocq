(** A worker's true claim derives its fresh promise from the actual
    shared invariant, and installation preserves that invariant. Failed
    claims need no fresh promise. The logical view-prefix obligation
    remains separate from this operational freshness result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelInstallClaim SourceParallelInstallCursor
 SourceParallelInstallTiming SourceLiveReferenceWrites SourcePoolLive SourceStats SourceSchedulerWorkerControl SourceSchedulerWorkerTrace
 SourceSchedulerQueueActorTake SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCursorEntry
 SourceDiagnosticInstallPublication SourceDiagnosticConstructedInstall SourceWorkerSlotPrefix SourceDiagnosticPromiseView
 SourcePromiseProtocol SourceSchedulerQueueActorPublish SourceInstallPublicationControl.
Import ListNotations.
Unset Implicit Arguments.
From ConLeche Require Import SourceParallelPromiseInvariant.
Module SourceParallelWorkerFreshInstall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call who key s liveBefore timing out liveAfter finalStats continuation events:=exists claimed answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler claimed) /\
 SourceSchedulerQueueActorTake.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler claimed)answer /\
 SourceParallelInstallBody.promises claimed=SourceParallelInstallBody.promises s /\ SourceParallelInstallBody.waiting claimed=SourceParallelInstallBody.waiting s /\ SourceParallelInstallBody.mutex claimed=SourceParallelInstallBody.mutex s /\
 match answer with
 |false=>out=claimed /\ liveAfter=liveBefore /\ finalStats=timing /\ continuation=None /\ events=[SourceSchedulerWorkerControl.Taken SourceStats.WStats false]
 |true=>exists ts te,
  SourceParallelInstallTiming.Runs SourceParallelInstallBody.State SourceParallelInstallBody.Packet
   (SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs)who key
   (SourceParallelInstallTiming.mkState SourceParallelInstallBody.State SourceParallelInstallBody.Packet claimed liveBefore timing(SourceParallelInstallTiming.Start SourceParallelInstallBody.Packet))
   [SourceParallelInstallTiming.ClockRead ts;SourceParallelInstallTiming.LiveBegin;SourceParallelInstallTiming.InstallBody;SourceParallelInstallTiming.ClockRead te;SourceParallelInstallTiming.LiveIdle]
   (SourceParallelInstallTiming.mkState SourceParallelInstallBody.State SourceParallelInstallBody.Packet out liveAfter finalStats
     (SourceParallelInstallTiming.Done SourceParallelInstallBody.Packet(SourceDiagnosticInstallPublication.expected mode fuel pins ds hash parts key)continuation)) /\
  events=[SourceSchedulerWorkerControl.Taken SourceStats.WStats true;SourceSchedulerWorkerControl.Installed SourceStats.WStats continuation finalStats]
 end.
Theorem complete who key s timing liveValues liveBefore ts te previous low high:
 0<parts->SourceParallelPromiseInvariant.Holds s->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises s))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts)->
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->SourceLiveReferenceWrites.Model liveValues liveBefore->SourceLiveReferenceWrites.Ready who liveBefore->
 SourceParallelInstallTiming.Clock ts->SourceParallelInstallTiming.Clock te->exists out liveAfter finalStats continuation events,
 Call who key s liveBefore timing out liveAfter finalStats continuation events /\
 SourceParallelInstallBody.Resources ds hash base gate jobs who out /\ SourceParallelPromiseInvariant.Holds out /\
 (exists values,SourceLiveReferenceWrites.Model values liveAfter) /\ SourceLiveReferenceWrites.Ready who liveAfter /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing previous low high(SourceSchedulerWorkerControl.Take key))events
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats finalStats continuation low high SourceSchedulerWorkerControl.Choose).
Proof.
 intros Parts Fresh Prefix Resources Model Ready BeforeClock AfterClock.
 destruct(SourceParallelInstallClaim.complete ds hash base gate jobs who key s timing previous low high Resources)
 as(claimed & answer & Claimed & ClaimResources & Promises & Waiting & Mutex & Result & Successful & ClaimCursor & Advance).
 assert(ClaimFresh:SourceParallelPromiseInvariant.Holds claimed).
 { eapply SourceParallelPromiseInvariant.frame;[exact Claimed|exact(proj1 Resources)|exact Promises|exact Fresh]. }
 destruct answer.
 - destruct(Successful eq_refl)as[Inside[cell[At Ticket]]].
   assert(ClaimInitial:nth_error(SourceParallelInstallBody.promises claimed)key=Some(SourcePromiseProtocol.initial SourceDiagnosticPromiseView.Slot))by(eapply SourceParallelPromiseInvariant.claimed;[exact Resources|exact Fresh|exact Result|exact Promises]).
   assert(ClaimPrefix:SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot(SourceParallelInstallBody.promises claimed))(SourceDiagnosticConstructedInstall.slots mode fuel pins ds hash parts))by(rewrite Promises;exact Prefix).
   destruct(SourceParallelInstallCursor.complete mode fuel pins ds hash parts base gate jobs who key claimed cell Parts Inside ClaimInitial ClaimPrefix ClaimResources At Ticket)
   as(out & continuation & Body & OutResources & AfterPrefix & BodyCursor).
   destruct(SourceParallelInstallTiming.complete SourceParallelInstallBody.State SourceParallelInstallBody.Packet
   (SourceParallelInstallBody.Body mode fuel pins ds hash parts base gate jobs)who key claimed out _ continuation timing liveValues liveBefore ts te Body Model Ready BeforeClock AfterClock)
   as(liveAfter & Timed & LiveModel & LiveReady).
   exists out,liveAfter,(SourceStats.add timing key ts te),continuation,
   [SourceSchedulerWorkerControl.Taken SourceStats.WStats true;SourceSchedulerWorkerControl.Installed SourceStats.WStats continuation(SourceStats.add timing key ts te)].
   split.
   + exists claimed,true;split;[exact Claimed|split;[exact Result|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|exists ts,te;split;[exact Timed|reflexivity]]]]]].
   + split;[exact OutResources|split;[eapply SourceParallelPromiseInvariant.body;[exact Body|exact ClaimResources|exact ClaimFresh]|split;[eexists;exact LiveModel|split;[exact LiveReady|split]]]].
     * rewrite BodyCursor;exact ClaimCursor.
     * eapply SourceSchedulerWorkerTrace.more;[exact Advance|eapply SourceSchedulerWorkerTrace.more;[apply SourceSchedulerWorkerControl.installed|constructor]].
 - exists claimed,liveBefore,timing,None,[SourceSchedulerWorkerControl.Taken SourceStats.WStats false].
   split.
   + exists claimed,false;split;[exact Claimed|split;[exact Result|split;[exact Promises|split;[exact Waiting|split;[exact Mutex|repeat split;reflexivity]]]]].
   + split;[exact ClaimResources|split;[exact ClaimFresh|split;[exists liveValues;exact Model|split;[exact Ready|split;[exact ClaimCursor|]]]]].
     eapply SourceSchedulerWorkerTrace.more;[exact Advance|constructor].
Qed.
End Program.
End SourceParallelWorkerFreshInstall.
Print Assumptions SourceParallelWorkerFreshInstall.complete.
