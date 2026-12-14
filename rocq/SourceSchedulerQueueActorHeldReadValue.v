(** Source preparation only: not compiled or kernel accepted.
    A static Returned reply need not equal a reference's current value.
    For the ACTUAL held-count microstep history, a fresh invocation removes
    stale replies, and active=None derives absence of every pending writer.
    Its retained reply consequently equals the unchanged staged count.
    This preserves the old invariant and adds a history-derived fact. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorHeldReadPhases
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCountTicks SourceSchedulerRawDeferredState
 SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceDeferredCountAwait
 SourceDeferredStageCallbacks SourceDeferredCriticalStages SourceTreeCore
 SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSingleWriter
 SourceTypedRefReadOnlyValue SourceTypedRefReplyEvent SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorHeldReadValue.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module Q:=SourceSchedulerQueueActorState.
Module E:=SourceSchedulerQueueActorExecution.
Module R:=SourceSchedulerRawDeferredState.
Module N:=SourceDeferredConcurrentRefs.
Module K:=SourceSchedulerDeferredLock.
Module C:=SourceDeferredCriticalStages.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module W:=SourceTypedRefSingleWriter.
Module VRead:=SourceTypedRefReadOnlyValue.
Section Payload.
Context(V:Type)(who:nat).
Definition value q:=SourceSchedulerQueueActorCountTicks.value V q.
Definition Coherent(s:L.State V):Prop:=match L.phase V s with
 |L.ReadyRead|L.DispatchRead=>True
 |L.PendingRead=>forall answer,P.threads(L.ref V(L.runtime V s))who=P.Returned(inl answer)->answer=value(L.runtime V s)
 |L.ResumeRead answer|L.DoneRead answer=>answer=value(L.runtime V s)end.
Theorem no_writer hash base gate ds jobs s:L.Invariant V who hash base gate ds jobs s->
 W.Safe nat unit None(L.ref V(L.runtime V s)).
Proof.
 intro Before.
 pose proof(Q.shared_valid V hash base gate ds jobs(L.runtime V s)(proj1 Before))as Shared.
 pose proof(proj2(proj2(proj2(proj2(proj1(proj2 Shared))))))as Safe.
 unfold SourceDeferredStageCallbacks.count_permit in Safe.
 rewrite(L.inactive V who hash base gate ds jobs s Before)in Safe;exact Safe.
Qed.
Theorem read_event hash base gate ds jobs s caller raw event:
 L.Invariant V who hash base gate ds jobs s->
 P.tick caller(L.ref V(L.runtime V s))=Some(raw,event)->
 VRead.ReadEvent nat unit(value(L.runtime V s))event.
Proof.
 intros Before Tick.
 pose proof(Q.shared_valid V hash base gate ds jobs(L.runtime V s)(proj1 Before))as Shared.
 pose proof(proj1(proj2(proj2(proj1(proj2 Shared)))))as CountGood.
 exact(proj2(proj2(VRead.tick nat unit(value(L.runtime V s))_ caller raw event
  CountGood(no_writer hash base gate ds jobs s Before)Tick))).
Qed.
Lemma observed_control s raw event out number:
 VRead.ReadEvent nat unit number event->N.observe_count s raw event=Some out->N.control out=N.control s.
Proof.
 destruct event;cbn[VRead.ReadEvent];intros Pure Observe;try contradiction;
 cbn[N.observe_count]in Observe;injection Observe as Equal;subst out;reflexivity.
Qed.
Theorem value_one hash base gate ds jobs before after:L.Step V who before after->
 L.Invariant V who hash base gate ds jobs before->value(L.runtime V after)=value(L.runtime V before).
Proof.
 intro Run;destruct Run as[q At|q raw At Call|q caller raw event out At Tick Observe|q answer At Reply|q answer At];intro Before;
 try reflexivity.
 pose proof(read_event hash base gate ds jobs(L.mkState V q L.PendingRead)caller raw event Before Tick)as Pure.
 unfold value,SourceSchedulerQueueActorCountTicks.value.
 change(C.count(K.queue(N.control out))=C.count(K.queue(N.control(E.raw V q)))).
 rewrite(observed_control(E.raw V q)raw event out _ Pure Observe);reflexivity.
Qed.
Theorem coherent_one hash base gate ds jobs before after:L.Step V who before after->
 L.Invariant V who hash base gate ds jobs before->Coherent before->Coherent after.
Proof.
 intro Run;pose proof(value_one hash base gate ds jobs before after Run)as ValueFrame.
 destruct Run as[q At|q raw At Call|q caller raw event out At Tick Observe|q answer At Reply|q answer At];intros Before Consistent;
 cbn[Coherent L.phase L.runtime]in Consistent|-*.
 - exact I.
 - intros answer Returned.
   change(P.threads raw who=P.Returned(inl answer))in Returned.
   rewrite(SourceTypedRefThreadFrames.invoke_owner nat unit(L.ref V q)who H.Get raw Call)in Returned;discriminate.
 - intros answer Returned.
   assert(Reference:L.ref V(E.refresh V q out)=raw).
   { exact(SourceDeferredCountAwait.observed_count(E.raw V q)raw event out Observe). }
   rewrite Reference in Returned.
   cbn[L.runtime]in ValueFrame;rewrite(ValueFrame Before).
   destruct(SourceTypedRefReplyEvent.tick nat unit(L.ref V q)caller raw event who answer Tick Returned)
    as[Old|[Read|[written Swap]]].
   + exact(Consistent answer Old).
   + pose proof(read_event hash base gate ds jobs(L.mkState V q L.PendingRead)caller raw event Before Tick)as Pure.
     rewrite Read in Pure;exact Pure.
   + pose proof(read_event hash base gate ds jobs(L.mkState V q L.PendingRead)caller raw event Before Tick)as Pure.
     rewrite Swap in Pure;contradiction.
 - exact(Consistent answer Reply).
 - exact Consistent.
Qed.
Theorem coherent_history hash base gate ds jobs n before after:L.Runs V who n before after->
 L.Invariant V who hash base gate ds jobs before->Coherent before->Coherent after.
Proof.
 intro Run;induction Run as[s|n s middle out First Rest IH];intros Before Consistent;[exact Consistent|].
 apply IH;[eapply L.one;[exact First|exact Before]|eapply coherent_one;[exact First|exact Before|exact Consistent]].
Qed.
Theorem value_history hash base gate ds jobs n before after:L.Runs V who n before after->
 L.Invariant V who hash base gate ds jobs before->value(L.runtime V after)=value(L.runtime V before).
Proof.
 intro Run;induction Run as[s|n s middle out First Rest IH];intro Before;[reflexivity|].
 rewrite(IH(L.one V who hash base gate ds jobs _ _ First Before)).
 exact(value_one hash base gate ds jobs _ _ First Before).
Qed.
(** History, rather than the static invariant or a supplied equality,
    ties the reply to the current logical count. The cell may be held by
    a reader, so this does not assert that its physical cell is Some n. *)
Theorem returned_current hash base gate ds jobs n q out answer:
 L.Invariant V who hash base gate ds jobs(L.mkState V q L.ReadyRead)->
 L.Runs V who n(L.mkState V q L.ReadyRead)(L.mkState V out(L.DoneRead answer))->
 answer=value out /\ value out=value q /\ P.Good answer(L.ref V out).
Proof.
 intros Before Run.
 pose proof(coherent_history hash base gate ds jobs _ _ _ Run Before I)as Current.
 change(answer=value out)in Current.
 pose proof(L.preserved V who hash base gate ds jobs _ _ _ Run Before)as After.
 pose proof(Q.shared_valid V hash base gate ds jobs out(proj1 After))as Shared.
 split;[exact Current|split;[exact(value_history hash base gate ds jobs _ _ _ Run Before)|]].
 rewrite Current;exact(proj1(proj2(proj2(proj1(proj2 Shared))))).
Qed.
Theorem idle_size hash base gate ds jobs s:L.Invariant V who hash base gate ds jobs s->
 value(L.runtime V s)=SourceTreeCore.size(C.tree(K.queue(N.control(E.raw V(L.runtime V s))))).
Proof.
 intro Before;apply K.inactive_agreement.
 - exact(proj1(proj1(proj2(Q.shared_valid V hash base gate ds jobs(L.runtime V s)(proj1 Before))))).
 - exact(L.inactive V who hash base gate ds jobs s Before).
Qed.
End Payload.
End SourceSchedulerQueueActorHeldReadValue.
Print Assumptions SourceSchedulerQueueActorHeldReadValue.no_writer.
Print Assumptions SourceSchedulerQueueActorHeldReadValue.returned_current.
Print Assumptions SourceSchedulerQueueActorHeldReadValue.idle_size.
