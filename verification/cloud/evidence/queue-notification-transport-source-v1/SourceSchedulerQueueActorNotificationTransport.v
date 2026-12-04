(** Source-only notification transport for the shared physical queue.
    Every private caller is rebased, including an exceptional held reader.
    No selected Returned caller or ambient all-active protocol is assumed.
    These are physical state lemmas, not new execution constructors or
    source-selected provider steps. Ordinary elaboration and kernel
    acceptance are pending; native wake/fairness claims are absent. *)
From ConLeche Require Import SourceSchedulerQueueActorState
 SourceSchedulerQueueActorRebase SourceSchedulerQueueActorIdleMutex
 SourceSchedulerDeferredCallerState SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredExecution SourceSchedulerDeferredActions
 SourceSchedulerIdleMutexActions SourceSchedulerDeferredLock
 SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly
 SourceSchedulerMutex SourceSchedulerMutexCallerFrames SourceSchedulerMutexFinite.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorNotificationTransport.
Module Q:=SourceSchedulerQueueActorState.
Module RB:=SourceSchedulerQueueActorRebase.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module Caller:=SourceSchedulerDeferredCallerState.
Module Raw:=SourceSchedulerRawDeferredState.
Module RX:=SourceSchedulerRawDeferredExecution.
Module A:=SourceSchedulerDeferredActions.
Module IA:=SourceSchedulerIdleMutexActions.
Module K:=SourceSchedulerDeferredLock.
Module N:=SourceDeferredConcurrentRefs.
Module TO:=SourceDeferredTreeModifyOnly.
Module M:=SourceSchedulerMutex.
Module MF:=SourceSchedulerMutexCallerFrames.
Module FM:=SourceSchedulerMutexFinite.
Section Payload.
Context(V:Type).
Definition raw(s:Q.State V):=Raw.raw V(Q.shared V s).
Definition mutex(s:Q.State V):=K.mutex(N.control(raw s)).

(** Exact setter equations; no supplied arbitrary frame relation. *)
Lemma shared s out:
 Q.shared V(IM.apply_mutex V s out)=A.sync V(Q.shared V s)out.
Proof. reflexivity. Qed.
Lemma locals s out observer:
 Q.actors V(IM.apply_mutex V s out)observer=Q.actors V s observer.
Proof. reflexivity. Qed.
Lemma routing s out:
 Raw.routing V(Q.shared V(IM.apply_mutex V s out))=Raw.routing V(Q.shared V s).
Proof. reflexivity. Qed.
Lemma tree_reference s out:
 N.tree_ref(raw(IM.apply_mutex V s out))=N.tree_ref(raw s).
Proof. reflexivity. Qed.
Lemma count_reference s out:
 N.count_ref(raw(IM.apply_mutex V s out))=N.count_ref(raw s).
Proof. reflexivity. Qed.
Lemma queue_control s out:
 K.queue(N.control(raw(IM.apply_mutex V s out)))=K.queue(N.control(raw s)).
Proof. reflexivity. Qed.
Lemma active s out:
 K.active(N.control(raw(IM.apply_mutex V s out)))=K.active(N.control(raw s)).
Proof. reflexivity. Qed.
Lemma transaction s out:
 Raw.transaction V(Q.shared V(IM.apply_mutex V s out))=Raw.transaction V(Q.shared V s).
Proof. reflexivity. Qed.
Lemma mutex_after s out:mutex(IM.apply_mutex V s out)=out.
Proof. reflexivity. Qed.
Theorem tree_only s out:TO.Only(raw s)->TO.Only(raw(IM.apply_mutex V s out)).
Proof. exact(fun Before=>Before). Qed.

Lemma references s out observer:
 RB.Phases V observer(Caller.shared V(Q.caller V observer s))(A.sync V(Q.shared V s)out).
Proof. rewrite Q.shared_caller;split;reflexivity. Qed.

(** This local rebase lemma exposes only the existing caller-validity
    obligations. The closed notification theorems below derive both
    premises from the actual primitive, for every actor. *)
Lemma rebase_preserved hash base gate ds jobs s out:
 Raw.Valid V hash base gate ds jobs(A.sync V(Q.shared V s)out)->
 (forall observer,M.threads(mutex s)observer=M.Acquiring->M.threads out observer=M.Acquiring)->
 Q.Valid V hash base gate ds jobs s->Q.Quiet V s->
 Q.Valid V hash base gate ds jobs(IM.apply_mutex V s out) /\ Q.Quiet V(IM.apply_mutex V s out).
Proof.
 intros Shared Acquiring Before Quiet;split;intro observer.
 - rewrite IM.caller;eapply RB.valid.
   + exact Shared.
   + apply references.
   + rewrite Q.shared_caller.
     change(M.threads(mutex s)observer=M.Acquiring->M.threads out observer=M.Acquiring).
     exact(Acquiring observer).
   + exact(Before observer).
 - rewrite IM.caller;eapply RB.quiet;[apply references|exact(Quiet observer)].
Qed.

Theorem wake_acquiring s sleeper out observer:
 M.wake sleeper(mutex s)=Some out->M.threads(mutex s)observer=M.Acquiring->
 M.threads out observer=M.Acquiring.
Proof. intros Wake Before;exact(MF.acquiring(mutex s)sleeper out observer Wake Before). Qed.

Theorem notify_all_acquiring s observer:
 M.threads(mutex s)observer=M.Acquiring->
 M.threads(M.notify_all(mutex s))observer=M.Acquiring.
Proof.
 intro Before;rewrite MF.notified_all;[exact Before|rewrite Before;discriminate].
Qed.

(** Raw physical projections do not identify or authorize a notifying
    source caller. The existing mutex primitive chooses a sleeper. *)
Theorem wake_physical hash base gate ds jobs s sleeper out:
 M.wake sleeper(mutex s)=Some out->
 RX.Step V hash base gate ds jobs(Q.shared V s)(Q.shared V(IM.apply_mutex V s out)).
Proof.
 intro Wake;eapply IM.actual with(operation:=IA.Wake sleeper)(who:=sleeper);
 [exact I|exact Wake].
Qed.

Theorem notify_all_physical hash base gate ds jobs s:
 RX.Step V hash base gate ds jobs(Q.shared V s)
  (Q.shared V(IM.apply_mutex V s(M.notify_all(mutex s)))).
Proof.
 eapply IM.actual with(operation:=IA.NotifyAll)(who:=0);[exact I|reflexivity].
Qed.

Theorem wake_preserved hash base gate ds jobs s sleeper out:
 Q.Valid V hash base gate ds jobs s->Q.Quiet V s->M.wake sleeper(mutex s)=Some out->
 Q.Valid V hash base gate ds jobs(IM.apply_mutex V s out) /\ Q.Quiet V(IM.apply_mutex V s out).
Proof.
 intros Before Quiet Wake;eapply rebase_preserved.
 - exact(A.notified V hash base gate ds jobs(Q.shared V s)sleeper out
    (Q.shared_valid V hash base gate ds jobs s Before)Wake).
 - intros observer Acquiring;exact(wake_acquiring s sleeper out observer Wake Acquiring).
 - exact Before.
 - exact Quiet.
Qed.

Theorem notify_all_preserved hash base gate ds jobs s:
 Q.Valid V hash base gate ds jobs s->Q.Quiet V s->
 Q.Valid V hash base gate ds jobs(IM.apply_mutex V s(M.notify_all(mutex s))) /\
 Q.Quiet V(IM.apply_mutex V s(M.notify_all(mutex s))).
Proof.
 intros Before Quiet;eapply rebase_preserved.
 - eapply RX.one;[exact(Q.shared_valid V hash base gate ds jobs s Before)|].
   exact(notify_all_physical hash base gate ds jobs s).
 - intros observer Acquiring;exact(notify_all_acquiring s observer Acquiring).
 - exact Before.
 - exact Quiet.
Qed.

Theorem wake_finite s sleeper out:
 FM.Good(mutex s)->M.wake sleeper(mutex s)=Some out->FM.Good(mutex(IM.apply_mutex V s out)).
Proof.
 intros Finite Wake;change(FM.Good out);eapply FM.one;[eapply M.notify_one;exact Wake|exact Finite].
Qed.

Theorem notify_all_finite s:
 FM.Good(mutex s)->FM.Good(mutex(IM.apply_mutex V s(M.notify_all(mutex s)))).
Proof.
 intro Finite;change(FM.Good(M.notify_all(mutex s)));eapply FM.one;[apply M.notify_everyone|exact Finite].
Qed.

Theorem wake_core hash base gate ds jobs s sleeper out:
 Q.Valid V hash base gate ds jobs s->Q.Quiet V s->TO.Only(raw s)->FM.Good(mutex s)->
 M.wake sleeper(mutex s)=Some out->
 Q.Valid V hash base gate ds jobs(IM.apply_mutex V s out) /\ Q.Quiet V(IM.apply_mutex V s out) /\
 TO.Only(raw(IM.apply_mutex V s out)) /\ FM.Good(mutex(IM.apply_mutex V s out)).
Proof.
 intros Before Quiet Only Finite Wake.
 destruct(wake_preserved hash base gate ds jobs s sleeper out Before Quiet Wake)as[After Ready].
 split;[exact After|split;[exact Ready|split;[apply tree_only;exact Only|eapply wake_finite;[exact Finite|exact Wake]]]].
Qed.

Theorem notify_all_core hash base gate ds jobs s:
 Q.Valid V hash base gate ds jobs s->Q.Quiet V s->TO.Only(raw s)->FM.Good(mutex s)->
 Q.Valid V hash base gate ds jobs(IM.apply_mutex V s(M.notify_all(mutex s))) /\
 Q.Quiet V(IM.apply_mutex V s(M.notify_all(mutex s))) /\
 TO.Only(raw(IM.apply_mutex V s(M.notify_all(mutex s)))) /\
 FM.Good(mutex(IM.apply_mutex V s(M.notify_all(mutex s)))).
Proof.
 intros Before Quiet Only Finite.
 destruct(notify_all_preserved hash base gate ds jobs s Before Quiet)as[After Ready].
 split;[exact After|split;[exact Ready|split;[apply tree_only;exact Only|apply notify_all_finite;exact Finite]]].
Qed.
End Payload.
End SourceSchedulerQueueActorNotificationTransport.
Print Assumptions SourceSchedulerQueueActorNotificationTransport.wake_core.
Print Assumptions SourceSchedulerQueueActorNotificationTransport.notify_all_core.
