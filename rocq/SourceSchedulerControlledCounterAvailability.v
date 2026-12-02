(** A completed local decrement restores the caller's availability at
    its selected count cell. All other count cells are unchanged. This
    is derived from actual request/tick/delivery operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterCells
 SourceSchedulerReplyMailbox SourceSchedulerReplyMirror SourceSchedulerLabelledRef
 SourceSchedulerCounterTickProgress SourceSchedulerCounterArrayCalls
 SourceSchedulerControlledCounterTicks SourceSchedulerControlledCursorConsume
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerCursorRecordEntry SourceSchedulerGlobalState SourceSchedulerRecordTrace.
Unset Implicit Arguments.
Module SourceSchedulerControlledCounterAvailability.
Module P:=SourceTypedRefProtocol.
Module C:=SourceSchedulerCounterCells.
Module MB:=SourceSchedulerReplyMailbox.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Q:=SourceSchedulerControlledCounterTicks.
Module Take:=SourceSchedulerControlledCursorConsume.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module G:=SourceSchedulerGlobalState.
Module AS:=SourceSchedulerQueueActorState.
Module AX:=SourceSchedulerQueueActorExecution.
Lemma delivered who cell final index ready:
 C.Valid final->C.deliver who cell=Some(final,(index,ready))->RE.Available who final.
Proof.
 intros Valid Call;unfold C.deliver in Call.
 destruct(MB.take who(C.mailbox cell))as[[mail[slot answer]]|]eqn:Read;[|discriminate].
 injection Call as Final Index Ready;subst final slot answer.
 destruct Valid as[Mirror Good].
 unfold MB.take in Read;destruct(MB.slots(C.mailbox cell)who)as[lo hi].
 destruct(lo<?hi);[|discriminate].
 destruct(P.threads(MB.reference(C.mailbox cell))who)as[| |f|v dup|f v|value|v]eqn:Thread;try discriminate.
 destruct value as[value|value];[discriminate|].
 injection Read as Mail Index Ready;subst mail.
 unfold RE.Available,SourceSchedulerCounterTickProgress.reference.
 unfold SourceSchedulerReplyMirror.Same in Mirror;cbn[C.counter C.mailbox MB.reference]in Mirror|-*.
 rewrite Mirror;right;exists(inr value);exact Thread.
Qed.
Section Payload.
Context(V:Type).
Theorem others key before events after:Q.Runs V key before events after->
 forall other,other<>key->
 nth_error(G.counts V(CT.scheduler V after))other=nth_error(G.counts V(CT.scheduler V before))other.
Proof.
 intro Run;induction Run as[s|s cell who next event events out At Tick Rest IH];intros other Different.
 - reflexivity.
 - rewrite(IH other Different);apply SourceSchedulerCounterArrayCalls.other;exact Different.
Qed.
Theorem consume hash base gate ds jobs who key before after ready:
 AS.Valid V hash base gate ds jobs before->AS.Quiet V before->RE.Ready V who before->
 Take.Call V who key before after ready->RE.Ready V who after.
Proof.
 intros Valid Quiet Available Call.
 pose proof(Take.actual V hash base gate ds jobs who key before after ready Call)as Primitive.
 pose proof(SourceSchedulerRecordTrace.primitive_actual V hash base gate ds jobs before after Primitive)as Actual.
 pose proof(proj1(AX.history V hash base gate ds jobs before after Actual Valid Quiet))as AfterValid.
 destruct(SourceSchedulerCursorRecordEntry.global V hash base gate ds jobs after AfterValid)as[Publications[Cursor[Cells Size]]].
 destruct Call as(local & cell & requested & middle & events & returned & final & index & Local & At & Request & Ticks & Last & Reply & After).
 subst after;intros other value Found.
 destruct(Nat.eq_dec other key)as[->|Different].
 - assert(FinalAt:nth_error(G.counts V(CT.scheduler V(Take.delivered V middle key final index ready)))key=Some final).
   { eapply SourceSchedulerCounterArrayCalls.same;exact Last. }
   rewrite FinalAt in Found;injection Found as Equal;subst value.
   eapply delivered;[eapply SourceSchedulerCounterArrayCalls.member;[exact Cells|exact FinalAt]|exact Reply].
 - change(nth_error(ExportRoundsSet.ExportRoundsSet.set C.Cell(G.counts V(CT.scheduler V middle))key final)other=Some value)in Found.
   rewrite SourceSchedulerCounterArrayCalls.other in Found by exact Different.
   rewrite(others key _ _ _ Ticks other Different)in Found.
   change(nth_error(ExportRoundsSet.ExportRoundsSet.set C.Cell(G.counts V(CT.scheduler V before))key requested)other=Some value)in Found.
   rewrite SourceSchedulerCounterArrayCalls.other in Found by exact Different.
   exact(Available other value Found).
Qed.
End Payload.
End SourceSchedulerControlledCounterAvailability.
Print Assumptions SourceSchedulerControlledCounterAvailability.consume.
