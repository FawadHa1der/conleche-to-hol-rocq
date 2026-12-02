(** A stop caller can finish after an actual finite sequence of foreign
    scheduler instructions frees the mutex. The waiting sequence preserves
    its suspended actor and acquisition phase at every step. This proves
    finite continuation, not fairness of arbitrary infinite schedules. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerStopControl SourceSchedulerControlledStopNotify
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorState
 SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerIdleMutexActions SourceSchedulerIdleMutexFacts SourceSchedulerMutex
 SourceDeferredCallerProgram SourceDeferredCallerLockGrammar SourceSchedulerQueueActorMutexProtocol.
Unset Implicit Arguments.
Module SourceSchedulerStopControlProgress.
Section Payload.
Context(V:Type).
Section Program.
Variables(hash:Syntax.Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate:nat)(ds:list Syntax.Declaration)(jobs who:nat).
Inductive Waiting:SourceSchedulerQueueActorState.State V->SourceSchedulerQueueActorState.State V->Prop:=
 |waiting_done:forall s,Waiting s s
 |waiting_more:forall s mid out,
   SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s mid->
   SourceSchedulerQueueActorPacketOrigin.records V mid=SourceSchedulerQueueActorPacketOrigin.records V s->
   SourceSchedulerQueueActorState.actors V mid who=SourceSchedulerQueueActorState.actors V s who->
   SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V mid)who=
    SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V s)who->
   Waiting mid out->Waiting s out.
Theorem waiting_frames before after:Waiting before after->
 SourceSchedulerQueueActorState.actors V after who=SourceSchedulerQueueActorState.actors V before who /\
 SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V after)who=
 SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V before)who.
Proof.
 intro Run;induction Run as[s|s mid out Actual Records Actor Thread Tail[Actors Threads]].
 - split;reflexivity.
 - split;[exact(eq_trans Actors Actor)|exact(eq_trans Threads Thread)].
Qed.
Theorem waiting_runs before after:Waiting before after->
 SourceSchedulerStopControl.Runs V hash base gate ds jobs who
 (SourceSchedulerStopControl.state V before SourceSchedulerStopControl.Acquiring)
 (SourceSchedulerStopControl.state V after SourceSchedulerStopControl.Acquiring).
Proof.
 intro Run;induction Run as[s|s mid out Actual Records Actor Thread Tail IH].
 - constructor.
 - eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.foreign;[exact Actual|exact Records|exact Actor|exact Thread]|exact IH].
Qed.
Theorem append before mid after:
 SourceSchedulerStopControl.Runs V hash base gate ds jobs who before mid->
 SourceSchedulerStopControl.Runs V hash base gate ds jobs who mid after->
 SourceSchedulerStopControl.Runs V hash base gate ds jobs who before after.
Proof.
 intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerStopControl.more;[exact H|apply IHRun;exact Tail]].
Qed.
Theorem resumed before requested available:
 SourceSchedulerStopControl.Ready V who before->
 SourceSchedulerMutex.begin who(SourceSchedulerStopControl.mutex V before)=Some requested->
 Waiting(SourceSchedulerQueueActorIdleMutex.apply_mutex V before requested)available->
 SourceSchedulerMutex.owner(SourceSchedulerStopControl.mutex V available)=None->
 exists after,SourceSchedulerStopControl.Call V hash base gate ds jobs who before after.
Proof.
 intros Ready Request Wait Free.
 destruct(waiting_frames _ _ Wait)as[Actor Thread].
 assert(At:SourceSchedulerStopControl.Ready V who available).
 { destruct Ready as[answer Ready];exists answer;rewrite Actor;exact Ready. }
 assert(Acquiring:SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V available)who=SourceSchedulerMutex.Acquiring).
 { rewrite Thread;exact(proj2(SourceSchedulerIdleMutexFacts.requested who _ requested Request)). }
 assert(Acquire:exists acquired,SourceSchedulerMutex.acquire who(SourceSchedulerStopControl.mutex V available)=Some acquired).
 { eexists;unfold SourceSchedulerMutex.acquire;rewrite Free,Acquiring;reflexivity. }
 destruct Acquire as[acquired Acquire].
 destruct(SourceSchedulerIdleMutexFacts.acquired who _ acquired Acquire)as[_[Owner Held]].
 assert(Unlock:exists released,SourceSchedulerMutex.unlock who acquired=Some released).
 { eexists;unfold SourceSchedulerMutex.unlock;rewrite Owner,Held,PeanoNat.Nat.eqb_refl;reflexivity. }
 destruct Unlock as[released Unlock].
 set(locked:=SourceSchedulerQueueActorIdleMutex.apply_mutex V available acquired).
 set(unlocked:=SourceSchedulerQueueActorIdleMutex.apply_mutex V locked released).
 exists(SourceSchedulerQueueActorIdleMutex.apply_mutex V unlocked(SourceSchedulerMutex.notify_all released)).
 unfold SourceSchedulerStopControl.Call.
 eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.request;[exact Ready|exact Request]|].
 eapply append;[exact(waiting_runs _ _ Wait)|].
 eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.acquire;[exact At|exact Acquire]|].
 eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.release;[exact At|exact Unlock]|].
 eapply SourceSchedulerStopControl.more;[apply SourceSchedulerStopControl.notify;exact At|constructor].
Qed.
Theorem existing before after:SourceSchedulerControlledStopNotify.Call V who before after->
 SourceSchedulerStopControl.Call V hash base gate ds jobs who before after.
Proof.
 intros[answer[Actor Run]];unfold SourceSchedulerControlledStopNotify.run in Run.
 destruct(SourceSchedulerMutex.begin who(SourceSchedulerControlledStopNotify.mutex V before))as[requested|]eqn:Request;[|discriminate].
 destruct(SourceSchedulerMutex.acquire who requested)as[acquired|]eqn:Acquire;[|discriminate].
 destruct(SourceSchedulerMutex.unlock who acquired)as[released|]eqn:Release;[|discriminate].
 injection Run as Out;subst after;unfold SourceSchedulerStopControl.Call.
 eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.request;[exists answer;exact Actor|exact Request]|].
 eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.acquire;[exists answer;exact Actor|exact Acquire]|].
 eapply SourceSchedulerStopControl.more;[eapply SourceSchedulerStopControl.release;[exists answer;exact Actor|exact Release]|].
 eapply SourceSchedulerStopControl.more;[apply SourceSchedulerStopControl.notify;exists answer;exact Actor|constructor].
Qed.
Theorem released_other other before after:
 who<>other->SourceSchedulerStopControl.Ready V other before->
 SourceSchedulerStopControl.Inactive V before->
 SourceSchedulerMutex.unlock other(SourceSchedulerStopControl.mutex V before)=Some after->
 Waiting before(SourceSchedulerQueueActorIdleMutex.apply_mutex V before after) /\
 SourceSchedulerMutex.owner after=None.
Proof.
 intros Different[answer Actor]Inactive Unlock;split.
 - eapply waiting_more;[eapply SourceSchedulerQueueActorAmbientExecution.idle with(operation:=SourceSchedulerIdleMutexActions.Release)(who:=other)(answer:=answer);[exact Actor|exact Inactive|exact Unlock]|reflexivity|reflexivity| |constructor].
   change(SourceSchedulerMutex.threads after who=SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V before)who).
   unfold SourceSchedulerMutex.unlock in Unlock.
   destruct(SourceSchedulerMutex.owner(SourceSchedulerStopControl.mutex V before));destruct(SourceSchedulerMutex.threads(SourceSchedulerStopControl.mutex V before)other);try discriminate.
   destruct(other=?n);try discriminate;injection Unlock as Equal;subst after.
   cbn[SourceSchedulerMutex.leave SourceSchedulerMutex.threads];apply SourceSchedulerMutex.other;exact Different.
 - exact(proj1(SourceSchedulerIdleMutexFacts.unlocked other _ after Unlock)).
Qed.
End Program.
End Payload.
End SourceSchedulerStopControlProgress.
Print Assumptions SourceSchedulerStopControlProgress.resumed.
Print Assumptions SourceSchedulerStopControlProgress.existing.
Print Assumptions SourceSchedulerStopControlProgress.released_other.
