(** One literal held-lock waitDone iteration: read the actual record;
    done unlocks/resets/accounts and returns, otherwise the actual wait
    releases the mutex and registers a sleeper. No wakeup is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitResources SourceParallelWaitRead
 SourceParallelWaitFinish SourceParallelWaitMutex SourceParallelInstallTiming SourceCommitMutexCalls SourceSchedulerMutex
 SourceTypedRefProtocol SourceTypedRefGetCall SourceSchedulerQueueActorPeek SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorCursorEntry.
Unset Implicit Arguments.
Module SourceParallelWaitIteration.
Inductive Result:=Returned(packet:SourceParallelInstallBody.Packet)|Sleeping.
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call who key s countersBefore t0 t1 out countersAfter result:=exists observed answer,
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler observed) /\
 SourceSchedulerQueueActorPeek.Result SourceParallelInstallBody.Packet who key(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler observed)answer /\
 SourceParallelInstallBody.promises observed=SourceParallelInstallBody.promises s /\
 SourceParallelInstallBody.waiting observed=SourceParallelInstallBody.waiting s /\
 SourceParallelInstallBody.mutex observed=SourceParallelInstallBody.mutex s /\
 match answer with
 |Some packet=>SourceParallelWaitFinish.Run who observed countersBefore t0 t1 out countersAfter /\ result=Returned packet
 |None=>SourceSchedulerMutex.wait who(SourceParallelInstallBody.mutex observed)=Some(SourceParallelInstallBody.mutex out) /\
   SourceParallelWaitMutex.Frame observed out /\ countersAfter=countersBefore /\ result=Sleeping
 end.
Definition Endpoint who result out:=match result with
 |Returned _=>SourceParallelInstallBody.Resources ds hash base gate jobs who out
 |Sleeping=>SourceParallelWaitResources.Ready ds hash base gate jobs who out /\ SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex out)who=SourceSchedulerMutex.Sleeping
 end.
Theorem complete who key s countersBefore counterValue t0 t1:
 SourceParallelWaitResources.Ready ds hash base gate jobs who s->SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex s)->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit who countersBefore->
 SourceParallelInstallTiming.Clock t1->exists out countersAfter result,
 Call who key s countersBefore t0 t1 out countersAfter result /\ Endpoint who result out /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceTypedRefGetCall.Available(list nat)unit who countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Ready Held CounterGood CounterReady Clock.
 destruct(SourceParallelWaitRead.complete ds hash base gate jobs who key s Ready)
 as(observed & answer & Read & Actual & ObservedReady & Promises & WaitRef & Mutex & Cursor).
 assert(ObservedHeld:SourceCommitMutexCalls.Held who(SourceParallelInstallBody.mutex observed))by(rewrite Mutex;exact Held).
 destruct answer as[packet|].
 - destruct(SourceParallelWaitFinish.complete ds hash base gate jobs who observed countersBefore counterValue t0 t1 ObservedReady ObservedHeld CounterGood CounterReady Clock)
   as(out & countersAfter & Finished & Resources & Reset & OutCounterReady & OutCounterGood).
   pose proof Finished as Frame;destruct Frame as(resetEvents & old & counterEvents & value & Unlock & Swap & ClockRead & Modified & SamePromises & SameScheduler).
   exists out,countersAfter,(Returned packet);split.
   + exists observed,(Some packet);split;[exact Read|split;[exact Actual|split;[exact Promises|split;[exact WaitRef|split;[exact Mutex|split;[exact Finished|reflexivity]]]]]].
   + split;[exact Resources|split;[rewrite SameScheduler;exact Read|split;[rewrite SamePromises;exact Promises|split;[rewrite SameScheduler;exact Cursor|split;assumption]]]].
 - destruct(SourceParallelWaitMutex.sleep ds hash base gate jobs who observed ObservedReady ObservedHeld)
   as(out & Wait & OutReady & Owner & Thread & Frame).
   pose proof Frame as Fields;destruct Fields as(SamePromises & SameScheduler & SameWaiting).
   exists out,countersBefore,Sleeping;split.
   + exists observed,None;split;[exact Read|split;[exact Actual|split;[exact Promises|split;[exact WaitRef|split;[exact Mutex|split;[exact Wait|split;[exact Frame|split;reflexivity]]]]]]].
   + split;[split;assumption|split;[rewrite SameScheduler;exact Read|split;[rewrite SamePromises;exact Promises|split;[rewrite SameScheduler;exact Cursor|split;[exact CounterReady|exists counterValue;exact CounterGood]]]]].
Qed.
End Program.
End SourceParallelWaitIteration.
Print Assumptions SourceParallelWaitIteration.complete.
