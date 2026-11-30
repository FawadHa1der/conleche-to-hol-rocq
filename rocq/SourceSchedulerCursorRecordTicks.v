(** Actual shared cursor calls and ticks lift into the simultaneous queue
    execution. Other cursor owners may finish during a pending call; all
    counter cells, release buffers and private queue controls are framed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerGlobalState SourceSchedulerGlobalSteps
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting SourceSchedulerQueueActorPaths
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState.
Import ListNotations.
From ConLeche Require Import SourceSchedulerQueueActorCursorTicks.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordTicks.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module T:=SourceTypedRefTickRuns.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module G:=SourceSchedulerGlobalState.
Module GS:=SourceSchedulerGlobalSteps.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Definition reference s:=W.reference(CE.cursor V s).
Definition records s:=G.records V(CT.scheduler V s).
Definition move s walk:=CT.advanced V s None None(GS.walked V(CT.scheduler V s)walk)None.
Definition Stable s out:=G.counts V(CT.scheduler V out)=G.counts V(CT.scheduler V s) /\
 SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\ CT.Locals V s out /\ CT.Physical V s out /\ CT.receipts V out=CT.receipts V s.
Lemma stable_refl s:Stable s s.
Proof. split;[reflexivity|split;[reflexivity|split;[intro;reflexivity|split;[split;reflexivity|reflexivity]]]]. Qed.
Lemma stable_trans s mid out:Stable s mid->Stable mid out->Stable s out.
Proof.
 intros[Counts1[Buffers1[Locals1[[Raw1 Tx1]Receipts1]]]][Counts2[Buffers2[Locals2[[Raw2 Tx2]Receipts2]]]].
 split;[rewrite Counts2;exact Counts1|split;[rewrite Buffers2;exact Buffers1|split;[intro who;rewrite Locals2;apply Locals1|split;[split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1]|rewrite Receipts2;exact Receipts1]]]].
Qed.
Lemma moved s walk:CE.cursor V(move s walk)=walk /\ Stable s(move s walk) /\ records(move s walk)=records s.
Proof.
 pose proof(SourceSchedulerQueueActorCursorTicks.moved V s walk)as[Cursor Frame].
 split;[exact Cursor|split;[exact Frame|reflexivity]].
Qed.
Theorem call hash base gate ds jobs s who raw:
 H.invoke nat nat who(H.ModifyGet(C.claim(length ds)))(reference s)=Some raw->exists out,
 AX.Step V hash base gate ds jobs s out /\ CE.cursor V out=W.invoked(CE.cursor V s)raw /\ Stable s out /\ records out=records s.
Proof.
 intro Call;exists(move s(W.invoked(CE.cursor V s)raw));split.
 - apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply GS.cursor_call;exact Call.
 - apply moved.
Qed.
Theorem tick hash base gate ds jobs s who raw event:
 P.tick who(reference s)=Some(raw,event)->exists out,
 AX.Step V hash base gate ds jobs s out /\ CE.cursor V out=W.ticked(CE.cursor V s)raw event /\ Stable s out /\ records out=records s.
Proof.
 intro Tick;exists(move s(W.ticked(CE.cursor V s)raw event));split.
 - apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply GS.cursor_tick;exact Tick.
 - apply moved.
Qed.
Lemma tick_reference s raw event:W.reference(W.ticked s raw event)=raw.
Proof. destruct event;reflexivity. Qed.
Theorem history hash base gate ds jobs first events last:T.Runs nat nat first events last->forall s,
 reference s=first->exists out,AX.Runs V hash base gate ds jobs s out /\ reference out=last /\ Stable s out /\ records out=records s.
Proof.
 intro Run;induction Run as[first|first who event middle events last Tick Rest IH];intros s Ref.
 - exists s;split;[constructor|split;[exact Ref|split;[apply stable_refl|reflexivity]]].
 - assert(Call:P.tick who(reference s)=Some(middle,event))by(rewrite Ref;exact Tick).
   destruct(tick hash base gate ds jobs s who middle event Call)as[mid[One[Cursor [Frame1 Records1]]]].
   assert(MidRef:reference mid=middle)by(unfold reference;rewrite Cursor;apply tick_reference).
   destruct(IH mid MidRef)as[out[Tail[Last [Frame2 Records2]]]].
   exists out;split;[eapply AX.more;[exact One|exact Tail]|split;[exact Last|split;[eapply stable_trans;eassumption|rewrite Records2;exact Records1]]].
Qed.
End Payload.
End SourceSchedulerCursorRecordTicks.
Print Assumptions SourceSchedulerCursorRecordTicks.history.
