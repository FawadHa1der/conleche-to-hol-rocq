(** The literal release first/rest and commit deferRecord branches.
    Empty/singleton release returns immediately. Longer release buffers
    reserve the tail after an actual lock acquisition; the first key and
    notification count are carried until the later unlock/notify return. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerDeferredLockedEntry SourceSchedulerDeferredActions
 SourceSchedulerRawDeferredEntry SourceSchedulerRawDeferredState SourceSchedulerRoutedState
 SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerDeferredReleasePlan.
Inductive Plan:=Immediate(answer:option nat)|Queued(kept records:list nat)(answer:option nat)(notifications:nat).
Definition release(local:list nat):=match local with
 |[]=>Immediate None|[first]=>Immediate(Some first)
 |first::second::rest=>Queued[first](second::rest)(Some first)(length(second::rest))end.
Definition defer key:=Queued[][key]None 1.
Theorem queued local kept records answer notifications:release local=Queued kept records answer notifications->
 local=kept++records /\ answer=hd_error local /\ kept=firstn 1 local /\ records<>[] /\ notifications=length records.
Proof.
 destruct local as[|first[|second rest]];cbn[release];try discriminate;intro Equal;
 injection Equal as Kept Records Answer Notifications;subst kept records answer notifications;
 split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[discriminate|reflexivity]]]].
Qed.
Theorem immediate local answer:release local=Immediate answer->answer=hd_error local /\ length local<=1.
Proof.
 destruct local as[|first[|second rest]];cbn[release];try discriminate;intro Equal;injection Equal as Answer;subst answer;
 split;[reflexivity|repeat constructor|reflexivity|repeat constructor].
Qed.
Section Payload.
Context(V:Type).
Theorem release_locked hash base gate ds jobs s who mutex kept records answer notifications:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->
 release(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who)=Queued kept records answer notifications->exists out,
 SourceSchedulerRawDeferredEntry.enqueue V who kept records(SourceSchedulerDeferredActions.sync V s mutex)=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 answer=hd_error(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who) /\ notifications=length records.
Proof.
 intros Before Acquire Plan;destruct(queued _ kept records answer notifications Plan)as[Layout[Answer[Kept[Nonempty Count]]]].
 destruct(SourceSchedulerDeferredLockedEntry.enqueue V hash base gate ds jobs s who mutex kept records Before Acquire Layout)as[out[Call Valid]].
 exists out;split;[exact Call|split;[exact Valid|split;assumption]].
Qed.
Theorem defer_locked hash base gate ds jobs s who mutex key:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=[key]->exists out,
 SourceSchedulerRawDeferredEntry.enqueue V who[][key](SourceSchedulerDeferredActions.sync V s mutex)=Some out /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out.
Proof. intros Before Acquire Layout;eapply SourceSchedulerDeferredLockedEntry.enqueue;[exact Before|exact Acquire|exact Layout]. Qed.
End Payload.
End SourceSchedulerDeferredReleasePlan.
Print Assumptions SourceSchedulerDeferredReleasePlan.release_locked.
Print Assumptions SourceSchedulerDeferredReleasePlan.defer_locked.
