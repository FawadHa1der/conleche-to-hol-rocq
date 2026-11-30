(** Literal waitDone entry through its first loop iteration. An actual
    incomplete read enters a sleeping state with a physically stored
    announcement; completed/missing reads return through their source
    branches. Wake/reacquire continuation is provided separately. *)
From ConLeche Require Import Syntax SourceParallelInstallBody SourceParallelWaitPrelude SourceParallelWaitIteration
 SourceParallelWaitAnnouncement SourceParallelWaitAnnounce SourceParallelWaitResources SourceParallelInstallTiming
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorPeek
 SourceTypedRefProtocol SourceTypedRefGetCall SourceSchedulerMutex.
Unset Implicit Arguments.
Module SourceParallelWaitStart.
Inductive Result:=Returned(packet:option SourceParallelInstallBody.Packet)|Sleeping(started:nat).
Section Program.
Variables(ds:list Declaration)(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Call who key s countersBefore t0 t1 out countersAfter result:=exists entered first,
 SourceParallelWaitPrelude.Call ds hash base gate jobs who key s t0 entered first /\
 match first with
 |SourceParallelWaitPrelude.Returned packet=>out=entered /\ countersAfter=countersBefore /\ result=Returned packet
 |SourceParallelWaitPrelude.Locked time=>exists next,
   SourceParallelWaitIteration.Call ds hash base gate jobs who key entered countersBefore time t1 out countersAfter next /\
   result=match next with SourceParallelWaitIteration.Returned packet=>Returned(Some packet)|SourceParallelWaitIteration.Sleeping=>Sleeping time end
 end.
Definition Endpoint who key result out:=match result with
 |Returned _=>SourceParallelInstallBody.Resources ds hash base gate jobs who out
 |Sleeping _=>SourceParallelWaitResources.Ready ds hash base gate jobs who out /\
   SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting out)=Some(S key) /\
   SourceSchedulerMutex.owner(SourceParallelInstallBody.mutex out)=None /\
   SourceSchedulerMutex.threads(SourceParallelInstallBody.mutex out)who=SourceSchedulerMutex.Sleeping
 end.
Lemma announcement who key s time entered started:
 SourceParallelWaitPrelude.Call ds hash base gate jobs who key s time entered(SourceParallelWaitPrelude.Locked started)->
 SourceTypedRefProtocol.cell(SourceParallelInstallBody.waiting entered)=Some(S key).
Proof.
 unfold SourceParallelWaitPrelude.Call.
 destruct(List.nth_error(SourceSchedulerQueueActorPeek.records SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s))key)as[cell|].
 - intros(observed & answer & Read & Actual & Promises & Waiting & Mutex & Branch).
   destruct answer as[packet|];[destruct Branch as[Out Impossible];discriminate|].
   destruct Branch as[Announce ResultEq];eapply SourceParallelWaitAnnouncement.announced;exact Announce.
 - intros[Out Impossible];discriminate.
Qed.
Theorem complete who key s countersBefore counterValue t0 t1:
 SourceParallelInstallBody.Resources ds hash base gate jobs who s->
 @SourceTypedRefProtocol.Good(list nat)unit counterValue countersBefore->SourceTypedRefGetCall.Available(list nat)unit who countersBefore->
 SourceParallelInstallTiming.Clock t0->SourceParallelInstallTiming.Clock t1->exists out countersAfter result,
 Call who key s countersBefore t0 t1 out countersAfter result /\ Endpoint who key result out /\
 SourceSchedulerQueueActorAmbientExecution.Runs SourceParallelInstallBody.Packet hash base gate ds jobs(SourceParallelInstallBody.scheduler s)(SourceParallelInstallBody.scheduler out) /\
 SourceParallelInstallBody.promises out=SourceParallelInstallBody.promises s /\
 SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler out)=SourceSchedulerQueueActorCursorEntry.cursor SourceParallelInstallBody.Packet(SourceParallelInstallBody.scheduler s) /\
 SourceTypedRefGetCall.Available(list nat)unit who countersAfter /\ (exists value,SourceTypedRefProtocol.Good value countersAfter).
Proof.
 intros Resources CounterGood CounterReady Clock0 Clock1.
 destruct(SourceParallelWaitPrelude.complete ds hash base gate jobs who key s t0 Resources Clock0)
 as(entered & first & Prelude & Entry & Before & EntryPromises & EntryCursor).
 destruct first as[packet|started].
 - exists entered,countersBefore,(Returned packet);split.
   + exists entered,(SourceParallelWaitPrelude.Returned packet);split;[exact Prelude|repeat split;reflexivity].
   + split;[exact Entry|split;[exact Before|split;[exact EntryPromises|split;[exact EntryCursor|split;[exact CounterReady|exists counterValue;exact CounterGood]]]]].
 - destruct Entry as[Ready Held].
   pose proof(announcement who key s t0 entered started Prelude)as Cell.
   destruct(SourceParallelWaitIteration.complete ds hash base gate jobs who key entered countersBefore counterValue started t1 Ready Held CounterGood CounterReady Clock1)
   as(out & countersAfter & next & Iterate & After & Actual & Promises & Cursor & Available & Good).
   exists out,countersAfter,(match next with SourceParallelWaitIteration.Returned packet=>Returned(Some packet)|SourceParallelWaitIteration.Sleeping=>Sleeping started end);split.
   + exists entered,(SourceParallelWaitPrelude.Locked started);split;[exact Prelude|exists next;split;[exact Iterate|reflexivity]].
   + split.
     * destruct next as[packet|];[exact After|].
       destruct(SourceParallelWaitAnnouncement.slept ds hash base gate jobs who key entered countersBefore started t1 out countersAfter Iterate)as[Waiting Rest].
       split;[exact(proj1 After)|split;[rewrite Waiting;exact Cell|exact Rest]].
     * split;[eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Before|exact Actual]|split;[rewrite Promises;exact EntryPromises|split;[rewrite Cursor;exact EntryCursor|split;assumption]]].
Qed.
End Program.
End SourceParallelWaitStart.
Print Assumptions SourceParallelWaitStart.complete.
