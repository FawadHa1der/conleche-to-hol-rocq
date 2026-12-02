(** Every step is an actual advance of one indexed dependency counter.
    No arbitrary scheduler instruction is accepted inside this call. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterCells
 SourceSchedulerCounterTickProgress SourceSchedulerCounterArrayCalls
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerRecordTrace.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerControlledCounterTicks.
Module P:=SourceTypedRefProtocol.
Module C:=SourceSchedulerCounterCells.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module G:=SourceSchedulerGlobalState.
Module GS:=SourceSchedulerGlobalSteps.
Module AX:=SourceSchedulerQueueActorExecution.
Section Payload.
Context(V:Type).
Definition moved s key cell event:=CT.advanced V s(Some(key,event))None
 (GS.replaced V(CT.scheduler V s)key cell)None.
Inductive Runs key:SourceSchedulerQueueActorState.State V->list(nat*P.Event nat nat)->SourceSchedulerQueueActorState.State V->Prop:=
 |done:forall s,Runs key s[]s
 |more:forall s cell who next event events out,
   nth_error(G.counts V(CT.scheduler V s))key=Some cell->
   C.advance who cell=Some(next,event)->Runs key(moved s key next event)events out->
   Runs key s((who,event)::events)out.
Theorem actual hash base gate ds jobs key s events out:Runs key s events out->
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs s out.
Proof.
 intro Run;induction Run as[s|s cell who next event events out At Tick Rest IH];[constructor|].
 eapply SourceSchedulerRecordTrace.primitive_more.
 - apply AX.routing;apply SourceSchedulerQueueActorRouting.scheduler;eapply GS.count_tick;[exact At|exact Tick].
 - reflexivity.
 - exact IH.
Qed.
Theorem cell s key old next event:nth_error(G.counts V(CT.scheduler V s))key=Some old->
 nth_error(G.counts V(CT.scheduler V(moved s key next event)))key=Some next.
Proof. intro At;eapply SourceSchedulerCounterArrayCalls.same;exact At. Qed.
Theorem complete first events last:SourceSchedulerCounterTickProgress.Runs first events last->forall s key,
 nth_error(G.counts V(CT.scheduler V s))key=Some first->exists out,
 Runs key s events out /\ nth_error(G.counts V(CT.scheduler V out))key=Some last.
Proof.
 intro Run;induction Run as[first|first who event middle events last Tick Rest IH];intros s key At.
 - exists s;split;[constructor|exact At].
 - destruct(IH(moved s key middle event)key(cell s key first middle event At))as[out[Tail Last]].
   exists out;split;[eapply more;[exact At|exact Tick|exact Tail]|exact Last].
Qed.
End Payload.
End SourceSchedulerControlledCounterTicks.
Print Assumptions SourceSchedulerControlledCounterTicks.actual.
Print Assumptions SourceSchedulerControlledCounterTicks.complete.
