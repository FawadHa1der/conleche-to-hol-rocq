(** Strengthens the checked release path with record preservation at every
    actual intermediate step, for the pending-caller execution bridge. *)
(** One complete release-loop iteration performs its actual indexed
    decrement, retains its boolean reply, and appends precisely a ready
    dependency. Its source frame advances once and counter call eligibility
    is restored, allowing the next iteration to be composed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterTickProgress
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterComplete SourceSchedulerQueueActorCounterTicks
 SourceSchedulerGlobalState SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorPaths SourceSchedulerRoutedState SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal.
Import ListNotations.
From ConLeche Require Import SourceSchedulerReleaseRecordEntry SourceSchedulerReleaseRecordCount SourceSchedulerCounterRecordFrames.
From ConLeche Require Import SourceSchedulerRecordTrace SourceSchedulerCounterRecordTrace SourceSchedulerReleaseTraceCount.
Unset Implicit Arguments.
Module SourceSchedulerReleaseTraceIteration.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who parent slot key:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorReleaseEntry.Ready V who s->
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V s))parent=Some slot->SourceReleaseFrameLifecycle.active slot=true->
 nth_error(SourceSchedulerReleaseTraversal.dependencies(SourceReleaseFrameLifecycle.frame slot))(SourceSchedulerReleaseTraversal.position(SourceReleaseFrameLifecycle.frame slot))=Some key->exists out actual,
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorReleaseEntry.Ready V who out /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))parent=Some(SourceSchedulerQueueActorReleaseEntry.next slot) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V out)who=(if (actual-1)=?0 then SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who++[key]else SourceSchedulerRoutedState.buffers V(SourceSchedulerQueueActorCounterTicks.routing V s)who) /\
 SourceSchedulerQueueActorCounterTicks.Locals V s out /\ SourceSchedulerQueueActorCounterTicks.Physical V s out /\ (exists index,SourceSchedulerQueueActorCounterTicks.receipts V out=SourceSchedulerQueueActorCounterTicks.receipts V s++[(key,(index,(actual-1)=?0))]) /\ SourceSchedulerCounterRecordFrames.Cursor V s out.
Proof.
 intros Valid Quiet Available Frame Active Read.
 destruct(SourceSchedulerReleaseRecordEntry.start V hash base gate ds jobs s who parent slot key Valid Available Frame Active Read)
 as[mid[cell[First[At[Waiting[FrameMid[Buffers1[Locals1[Physical1[Others1[Receipts1 Cursor1]]]]]]]]]]].
 destruct(SourceSchedulerQueueActorExecution.one V hash base gate ds jobs s mid First Valid Quiet)as[MidValid[MidQuiet Raw]].
 destruct(SourceSchedulerReleaseTraceCount.pending V hash base gate ds jobs mid key cell who MidValid MidQuiet At Waiting)
 as[out[actual[Run[After[Ready[Frames2[Buffers2[Locals2[Physical2[Others2[[final[FinalAt Returned]][[index Receipts2] Cursor2]]]]]]]]]]]].
 exists out,actual;split;[eapply SourceSchedulerRecordTrace.primitive_more;[exact First|exact(proj2 Cursor1)|exact Run]|split;[exact After|split;[exact Ready|split]]].
 - intros target value There;destruct(Nat.eq_dec target key)as[Equal|Different].
   + subst target;assert(Equal:value=final)by congruence;subst value;right;eexists;exact Returned.
   + apply Available with(key:=target);rewrite<-(Others1 target Different),<-(Others2 target Different);exact There.
 - split.
   + unfold SourceSchedulerQueueActorCounterTicks.Frames in Frames2;rewrite Frames2;exact FrameMid.
   + split;[rewrite Buffers2,Buffers1;reflexivity|split].
     * intro actor;rewrite Locals2;apply Locals1.
     * split.
       -- destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
       -- split;[exists index;rewrite Receipts2,Receipts1;reflexivity|].
          destruct Cursor1 as[Cursor1 Records1];destruct Cursor2 as[Cursor2 Records2];split;[rewrite Cursor2;exact Cursor1|rewrite Records2;exact Records1].
Qed.
End Payload.
End SourceSchedulerReleaseTraceIteration.
Print Assumptions SourceSchedulerReleaseTraceIteration.complete.
