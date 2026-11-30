(** The literal waitDone prefix: missing record, immediate completed
    reply, or a none reply followed by clock/announcement/lock. Its
    slow endpoint is the first check while actually holding the mutex. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceParallelWaitRead
 SourceParallelWaitAnnounce SourceParallelInstallTiming SourceCommitMutexCalls
 SourceSchedulerQueueActorPeek SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceParallelWaitPrelude.
Inductive Result:=Returned(packet:option SourceParallelInstallBody.Packet)|Locked(started:nat).
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call who key s time out result:=match nth_error(SourceSchedulerQueueActorPeek.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key with
 |None=>out=s /\ result=Returned None
 |Some cell=>exists observed answer,
   SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler observed) /\
   SourceSchedulerQueueActorPeek.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler observed)answer /\
   SourceParallelInstallBody.promises observed=SourceParallelInstallBody.promises s /\
   SourceParallelInstallBody.waiting observed=SourceParallelInstallBody.waiting s /\
   SourceParallelInstallBody.mutex observed=SourceParallelInstallBody.mutex s /\
   match answer with
   |Some packet=>out=observed /\ result=Returned(Some packet)
   |None=>SourceParallelWaitAnnounce.Run who key observed time out /\ result=Locked time
   end
 end.
Definition Endpoint who result out:=match result with
 |Returned _=>SourceParallelInstallBody.Resources ds hash base gate jobs who out
 |Locked _=>SourceParallelWaitResources.Ready ds hash base gate jobs who out /\ SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex out)
 end.
Theorem complete who key s time:SourceParallelInstallBody.Resources ds hash base gate jobs who s->SourceParallelInstallTiming.Clock time->exists out result,
 Call who key s time out result /\ Endpoint who result out /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s).
Proof.
 intros Resources Clock;pose proof Resources as Details;destruct Details as(Valid & Records & Release & WaitReady & Good & MutexValid & Finite & Free & Owner).
 destruct(nth_error(SourceSchedulerQueueActorPeek.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key)as[cell|]eqn:At.
 - destruct(SourceParallelWaitRead.complete ds hash base gate jobs who key s(SourceParallelWaitResources.from_body ds hash base gate jobs who s Resources))
   as(observed & answer & Read & Actual & Ready & Promises & WaitRef & Mutex & Cursor).
   destruct answer as[packet|].
   + exists observed,(Returned(Some packet));split.
     * unfold Call;rewrite At;exists observed,(Some packet);split;[exact Read|split;[exact Actual|split;[exact Promises|split;[exact WaitRef|split;[exact Mutex|split;reflexivity]]]]].
     * split.
       -- apply SourceParallelWaitResources.restored;[exact Ready|rewrite Mutex;exact Free|rewrite Mutex;exact Owner].
       -- split;[exact Read|split;assumption].
   + assert(ObservedFree:SourceCommitSignalMutex.SourceCommitSignalMutex.Free who(SourceParallelInstallBody.mutex observed))by(rewrite Mutex;exact Free).
     assert(ObservedOwner:SourceSchedulerMutex.SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex observed)=None)by(rewrite Mutex;exact Owner).
     destruct(SourceParallelWaitAnnounce.complete ds hash base gate jobs who key observed time Ready ObservedFree ObservedOwner Clock)
     as(out & Announce & OutReady & Held & Announced).
     pose proof Announce as Frame;destruct Frame as(ClockRead & events & old & Swap & Lock & SamePromises & SameScheduler).
     exists out,(Locked time);split.
     * unfold Call;rewrite At;exists observed,None;split;[exact Read|split;[exact Actual|split;[exact Promises|split;[exact WaitRef|split;[exact Mutex|split;[exact Announce|reflexivity]]]]]].
     * split;[split;assumption|split;[rewrite SameScheduler;exact Read|split;[rewrite SamePromises;exact Promises|rewrite SameScheduler;exact Cursor]]].
 - exists s,(Returned None);split;[unfold Call;rewrite At;split;reflexivity|split;[exact Resources|split;[constructor|split;reflexivity]]].
Qed.
End Program.
End SourceParallelWaitPrelude.
Print Assumptions SourceParallelWaitPrelude.complete.
