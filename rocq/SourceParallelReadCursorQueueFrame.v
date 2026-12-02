(** Cursor claims, indexed decrements and saturation leave the actual
    deferred queue/mutex and caller continuations unchanged. These frames
    carry the source idle-entry conditions through cursor selection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelReadCalls SourceParallelCallerMachine
 SourceParallelRuntimeControlledCursor SourceParallelRuntimeControlledConsume SourceParallelRuntimeControlledSkip
 SourceParallelRuntimeCursorLocal SourceParallelRuntimeCursorFresh SourceParallelRuntimeCursorBranch
 SourceSchedulerControlledCursorClaim SourceSchedulerControlledCounterFrames SourceSchedulerControlledCursorSkip
 SourceSchedulerCursorRecordTicks SourceSchedulerQueueActorState SourceSchedulerRawDeferredState
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorAmbientCalls SourceSchedulerMutex
 SourceParallelInstallBody SourceSchedulerDeferredLock SourceDeferredConcurrentRefs.
Unset Implicit Arguments.
Module SourceParallelReadCursorQueueFrame.
Module Q:=SourceParallelReadCalls.
Module C:=SourceParallelCallerMachine.
Module AS:=SourceSchedulerQueueActorState.
Module S:=SourceSchedulerRawDeferredState.
Section Result.
Context(T:Type).
Definition Frame before after:=
 (forall observer,AS.actors SourceParallelInstallBody.Packet(Q.scheduler T after)observer=
  AS.actors SourceParallelInstallBody.Packet(Q.scheduler T before)observer) /\
 S.raw SourceParallelInstallBody.Packet(Q.shared T after)=S.raw SourceParallelInstallBody.Packet(Q.shared T before) /\
 C.stop T after=C.stop T before.
Theorem trans before middle after:Frame before middle->Frame middle after->Frame before after.
Proof.
 intros[Locals1[Raw1 Stop1]][Locals2[Raw2 Stop2]];split.
 - intro observer;rewrite Locals2;apply Locals1.
 - split;[rewrite Raw2;exact Raw1|rewrite Stop2;exact Stop1].
Qed.
Theorem claimed ds owner before after value:
 SourceParallelRuntimeControlledCursor.Call T ds owner before after value->Frame before after.
Proof.
 intros[physical[Call After]];subst after.
 destruct(SourceSchedulerControlledCursorClaim.frame SourceParallelInstallBody.Packet(length ds)owner _ _ value Call)
  as[[Counts[Buffers[Locals[[Raw Transaction]Receipts]]]]Records].
 split;[exact Locals|split;[exact Raw|reflexivity]].
Qed.
Theorem consumed owner key before after ready:
 SourceParallelRuntimeControlledConsume.Call T owner key before after ready->Frame before after.
Proof.
 intros[physical[Call After]];subst after.
 destruct(SourceSchedulerControlledCounterFrames.consume SourceParallelInstallBody.Packet owner key _ _ ready Call)
  as[local[Take[Cursor[Buffers[Locals[Raw Transaction]]]]]].
 split;[exact Locals|split;[exact Raw|reflexivity]].
Qed.
Theorem skipped owner before after:
 SourceParallelRuntimeControlledSkip.Call T owner before after->Frame before after.
Proof. intros[physical[[Empty Physical]After]];subst physical;subst after;split;[intro;reflexivity|split;reflexivity]. Qed.
Theorem local owner low high before after ready:
 SourceParallelRuntimeCursorLocal.Executed T owner low high before after ready->Frame before after.
Proof. intros[Block[Inside Call]];eapply consumed;exact Call. Qed.
Theorem fresh ds owner low high before after events choice:
 SourceParallelRuntimeCursorFresh.Executed T ds owner low high before after events choice->Frame before after.
Proof.
 intros[Block[Empty[middle[key[Claim Branch]]]]];eapply trans;[eapply claimed;exact Claim|].
 destruct(key<?length ds).
 - destruct Branch as[ready[Local Rest]];eapply local;exact Local.
 - destruct Branch as[Skip Rest];eapply skipped;exact Skip.
Qed.
Theorem branch ds owner low high before after events choice:
 SourceParallelRuntimeCursorBranch.Executed T ds owner low high before after events choice->Frame before after.
Proof.
 unfold SourceParallelRuntimeCursorBranch.Executed;destruct(low<?high);intro Run.
 - destruct Run as[ready[Local Rest]];eapply local;exact Local.
 - eapply fresh;exact Run.
Qed.
Theorem phase owner before after:Frame before after->
 SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(Q.shared T after)=
 SourceSchedulerQueueActorMutexProtocol.phase SourceParallelInstallBody.Packet owner(Q.shared T before).
Proof.
 intros[Locals[Raw Stop]];unfold SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex;
 rewrite Raw;reflexivity.
Qed.
Theorem unowned before after:Frame before after->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T before))=None->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex SourceParallelInstallBody.Packet(Q.shared T after))=None.
Proof. intros[Locals[Raw Stop]]Owner;unfold SourceSchedulerQueueActorMutexProtocol.mutex in *;rewrite Raw;exact Owner. Qed.
End Result.
End SourceParallelReadCursorQueueFrame.
Print Assumptions SourceParallelReadCursorQueueFrame.branch.
