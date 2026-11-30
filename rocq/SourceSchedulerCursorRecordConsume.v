(** Complete one actual nextReady local-entry decrement. Its returned
    readiness is the actual counter reply; all release buffers and the
    consumed cursor state are preserved through that counter execution. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerLocalCursor
 SourceSchedulerCounterTickProgress SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerCursorRecordEntry SourceSchedulerCursorRecordCount SourceSchedulerQueueActorCounterTicks
 SourceSchedulerGlobalState SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorPaths SourceSchedulerRoutedState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordConsume.
Module P:=SourceTypedRefProtocol.
Module W:=SourceSchedulerLocalCursor.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module CE:=SourceSchedulerCursorRecordEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who local key:
 AS.Valid V hash base gate ds jobs s->AS.Quiet V s->RE.Ready V who s->
 W.consume who(CE.cursor V s)=Some(local,key)->exists out actual,
 AX.Runs V hash base gate ds jobs s out /\ AS.Valid V hash base gate ds jobs out /\ AS.Quiet V out /\ RE.Ready V who out /\
 CE.cursor V out=local /\ SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\
 CT.Locals V s out /\ CT.Physical V s out /\
 (exists index,CT.receipts V out=CT.receipts V s++[(key,(index,(actual-1)=?0))]) /\ SourceSchedulerGlobalState.records V(CT.scheduler V out)=SourceSchedulerGlobalState.records V(CT.scheduler V s).
Proof.
 intros Valid Quiet Available Take.
 destruct(CE.start V hash base gate ds jobs s who local key Valid Available Take)
 as[mid[cell[First[Cursor1[At[Waiting[Frames1[Buffers1[Locals1[Physical1[Others1 [Receipts1 Records1]]]]]]]]]]]].
 destruct(AX.one V hash base gate ds jobs s mid First Valid Quiet)as[MidValid[MidQuiet Raw]].
 destruct(SourceSchedulerCursorRecordCount.pending V hash base gate ds jobs mid key cell who MidValid MidQuiet At Waiting)
 as[out[actual[Run[After[Ready[Frames2[Buffers2[Locals2[Physical2[Others2[[final[FinalAt Returned]][[index Receipts2][Cursor2 Records2]]]]]]]]]]]]].
 exists out,actual;split;[eapply AX.more;[exact First|exact Run]|split;[exact After|split;[exact Ready|split]]].
 - intros target value There;destruct(Nat.eq_dec target key)as[Equal|Different].
   + subst target;assert(Equal:value=final)by congruence;subst value;right;eexists;exact Returned.
   + apply Available with(key:=target);rewrite<-(Others1 target Different),<-(Others2 target Different);exact There.
 - split;[unfold CE.cursor in *;rewrite Cursor2;exact Cursor1|split;[rewrite Buffers2;exact Buffers1|split]].
   + intro actor;rewrite Locals2;apply Locals1.
   + split.
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * split;[exists index;rewrite Receipts2,Receipts1;reflexivity|rewrite Records2;exact Records1].
Qed.
End Payload.
End SourceSchedulerCursorRecordConsume.
Print Assumptions SourceSchedulerCursorRecordConsume.complete.
