(** The literal counter path leaves every cursor, release buffer, private
    queue continuation and physical queue mutex/reference state intact. *)
From ConLeche Require Import SourceSchedulerControlledCounterTicks
 SourceSchedulerControlledCursorConsume SourceSchedulerQueueActorCounterTicks
 SourceSchedulerGlobalState SourceSchedulerRoutedState SourceSchedulerLocalCursor
 SourceSchedulerCursorRecordEntry.
Unset Implicit Arguments.
Module SourceSchedulerControlledCounterFrames.
Module Q:=SourceSchedulerControlledCounterTicks.
Module C:=SourceSchedulerControlledCursorConsume.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module G:=SourceSchedulerGlobalState.
Module R:=SourceSchedulerRoutedState.
Section Payload.
Context(V:Type).
Definition Frames before after:=G.cursor V(CT.scheduler V after)=G.cursor V(CT.scheduler V before) /\
 R.buffers V(CT.routing V after)=R.buffers V(CT.routing V before) /\
 CT.Locals V before after /\ CT.Physical V before after.
Lemma refl s:Frames s s.
Proof. split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;reflexivity]]]. Qed.
Lemma trans before middle after:Frames before middle->Frames middle after->Frames before after.
Proof.
 intros[Cursor1[Buffers1[Locals1[Raw1 Tx1]]]][Cursor2[Buffers2[Locals2[Raw2 Tx2]]]].
 split;[rewrite Cursor2;exact Cursor1|split;[rewrite Buffers2;exact Buffers1|split]].
 - intro who;rewrite Locals2;apply Locals1.
 - split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
Qed.
Lemma step s key cell event:Frames s(Q.moved V s key cell event).
Proof. split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;reflexivity]]]. Qed.
Theorem history key s events out:Q.Runs V key s events out->Frames s out.
Proof.
 intro Run;induction Run;[apply refl|eapply trans;[apply step|exact IHRun]].
Qed.
Theorem consume who key before after ready:C.Call V who key before after ready->
 exists local,SourceSchedulerLocalCursor.consume who(SourceSchedulerCursorRecordEntry.cursor V before)=Some(local,key) /\
 SourceSchedulerCursorRecordEntry.cursor V after=local /\
 R.buffers V(CT.routing V after)=R.buffers V(CT.routing V before) /\
 CT.Locals V before after /\ CT.Physical V before after.
Proof.
 intros(local & cell & requested & middle & events & returned & final & index & Take & At & Request & Ticks & Last & Reply & After).
 destruct(history key _ _ _ Ticks)as[Cursor[Buffers[Locals[Raw Tx]]]].
 subst after;exists local;split;[exact Take|split].
 - change(G.cursor V(CT.scheduler V middle)=local);rewrite Cursor;reflexivity.
 - split;[exact Buffers|split;[exact Locals|split;[exact Raw|exact Tx]]].
Qed.
End Payload.
End SourceSchedulerControlledCounterFrames.
Print Assumptions SourceSchedulerControlledCounterFrames.consume.
