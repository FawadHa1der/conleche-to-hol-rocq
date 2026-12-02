(** Only actual cursor-reference ticks occur in this trace. Their labels
    retain each physical caller, including a foreign holder completing
    before the selected claim. Every intermediate record array is framed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefTickRuns
 SourceSchedulerLocalCursor SourceSchedulerCursorRecordTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerGlobalSteps SourceSchedulerRecordTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledCursorTicks.
Module P:=SourceTypedRefProtocol.
Module W:=SourceSchedulerLocalCursor.
Module T:=SourceSchedulerCursorRecordTicks.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Inductive Runs:SourceSchedulerQueueActorState.SourceSchedulerQueueActorState.State V->
 list(nat*P.Event nat nat)->SourceSchedulerQueueActorState.SourceSchedulerQueueActorState.State V->Prop:=
 |done:forall s,Runs s [] s
 |more:forall s who raw event events out,
   P.tick who(T.reference V s)=Some(raw,event)->
   Runs(T.move V s(W.ticked(CE.cursor V s)raw event))events out->
   Runs s((who,event)::events)out.
Theorem append s events mid tail out:Runs s events mid->Runs mid tail out->Runs s(events++tail)out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|cbn;eapply more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem actual hash base gate ds jobs s events out:Runs s events out->
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out.
Proof.
 intro Run;induction Run as[s|s who raw event events out Tick Rest IH];[constructor|].
 eapply SourceSchedulerRecordTrace.primitive_more.
 - apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;
   eapply SourceSchedulerGlobalSteps.cursor_tick;exact Tick.
 - reflexivity.
 - exact IH.
Qed.
Theorem frame s events out:Runs s events out->T.Stable V s out /\ T.records V out=T.records V s.
Proof.
 intro Run;induction Run as[s|s who raw event events out Tick Rest IH].
 - split;[apply T.stable_refl|reflexivity].
 - destruct(T.moved V s(W.ticked(CE.cursor V s)raw event))as[Cursor[First Records]].
   destruct IH as[Last Final];split;[eapply T.stable_trans;eassumption|rewrite Final;exact Records].
Qed.
Theorem reference s events out:Runs s events out->
 SourceTypedRefTickRuns.Runs nat nat(T.reference V s)events(T.reference V out).
Proof.
 intro Run;induction Run as[s|s who raw event events out Tick Rest IH];[constructor|].
 eapply SourceTypedRefTickRuns.more;[exact Tick|].
 assert(Eq:T.reference V(T.move V s(W.ticked(CE.cursor V s)raw event))=raw).
 { unfold T.reference;rewrite(proj1(T.moved V s(W.ticked(CE.cursor V s)raw event)));apply T.tick_reference. }
 rewrite Eq in IH;exact IH.
Qed.
Theorem complete first events last:SourceTypedRefTickRuns.Runs nat nat first events last->forall s,
 T.reference V s=first->exists out,Runs s events out /\ T.reference V out=last.
Proof.
 intro Run;induction Run as[first|first who event middle events last Tick Rest IH];intros s Ref.
 - exists s;split;[constructor|exact Ref].
 - set(mid:=T.move V s(W.ticked(CE.cursor V s)middle event)).
   assert(Mid:T.reference V mid=middle).
   { unfold mid,T.reference;rewrite(proj1(T.moved V s(W.ticked(CE.cursor V s)middle event)));apply T.tick_reference. }
   destruct(IH mid Mid)as[out[Tail Last]];exists out;split;[eapply more;[rewrite Ref;exact Tick|exact Tail]|exact Last].
Qed.
End Payload.
End SourceSchedulerControlledCursorTicks.
Print Assumptions SourceSchedulerControlledCursorTicks.actual.
Print Assumptions SourceSchedulerControlledCursorTicks.complete.
