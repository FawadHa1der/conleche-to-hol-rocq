(** The private queue program determines whether its actor is free,
    acquiring, or holding the mutex. The pending lock case records the
    actual Acquiring phase separately from the unexecuted Lock instruction. *)
From ConLeche Require Import SourceDeferredCallerLockGrammar SourceDeferredCallerProgram
 SourceSchedulerDeferredCallerState SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller
 SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller SourceSchedulerRawDeferredState
 SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceSchedulerMutex SourceSchedulerQueueActorState.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorMutexProtocol.
Definition ModePhase mode phase:=match mode with
 |SourceDeferredCallerLockGrammar.Free=>phase=SourceSchedulerMutex.Idle \/ phase=SourceSchedulerMutex.Released
 |SourceDeferredCallerLockGrammar.Held=>phase=SourceSchedulerMutex.Held end.
Definition Running program phase:=exists mode,SourceDeferredCallerLockGrammar.Typed mode program /\ ModePhase mode phase.
Theorem awake program phase:Running program phase->phase<>SourceSchedulerMutex.Sleeping.
Proof. intros[mode[Typed Phase]];destruct mode;cbn[ModePhase]in Phase;destruct Phase as[Phase|Phase]||idtac;rewrite Phase;discriminate. Qed.
Theorem lock_free next phase:Running(SourceDeferredCallerProgram.Lock next)phase->ModePhase SourceDeferredCallerLockGrammar.Free phase.
Proof. intros[mode[Typed Phase]];inversion Typed;subst;exact Phase. Qed.
Theorem lock_next next phase:Running(SourceDeferredCallerProgram.Lock next)phase->SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Held next.
Proof. intros[mode[Typed Phase]];inversion Typed;subst;assumption. Qed.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)).
Definition phase(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerMutex.threads(mutex s)who.
Definition Valid(s:SourceSchedulerDeferredCallerState.State V):=match s with
 |SourceSchedulerDeferredCallerState.Locking _ state=>match SourceSchedulerDeferredLockCaller.control V state with
   |SourceSchedulerDeferredLockCaller.Running program=>Running program(phase(SourceSchedulerDeferredLockCaller.shared V state))
   |SourceSchedulerDeferredLockCaller.Waiting next=>SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Held next /\ phase(SourceSchedulerDeferredLockCaller.shared V state)=SourceSchedulerMutex.Acquiring end
 |state=>Running(SourceSchedulerDeferredCallerState.view V state)(phase(SourceSchedulerDeferredCallerState.shared V state))end.
Theorem not_sleeping s:Valid s->phase(SourceSchedulerDeferredCallerState.shared V s)<>SourceSchedulerMutex.Sleeping.
Proof.
 destruct s as[shared program|state|state|state|[shared control]];cbn[Valid SourceSchedulerDeferredCallerState.shared SourceSchedulerDeferredCallerState.view SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared];try apply awake.
 destruct control;cbn;[apply awake|intros[Typed Phase];rewrite Phase;discriminate].
Qed.
Theorem rebase s shared:phase shared=phase(SourceSchedulerDeferredCallerState.shared V s)->Valid s->Valid(SourceSchedulerQueueActorState.rebase V s shared).
Proof.
 destruct s as[old program|[old control]|[old control]|[old control]|[old control]];
 cbv beta iota zeta delta [SourceSchedulerQueueActorState.rebase SourceSchedulerQueueActorState.local SourceSchedulerQueueActorState.assemble Valid SourceSchedulerDeferredCallerState.shared SourceSchedulerDeferredCallerState.view SourceSchedulerCountReadCaller.shared SourceSchedulerTreeModifyCaller.shared SourceSchedulerCountModifyCaller.shared SourceSchedulerDeferredLockCaller.shared SourceSchedulerCountReadCaller.control SourceSchedulerTreeModifyCaller.control SourceSchedulerCountModifyCaller.control SourceSchedulerDeferredLockCaller.control];intro Phase;rewrite Phase;auto.
Qed.
Theorem initialized hash base gate ds jobs program:SourceDeferredCallerLockGrammar.Typed SourceDeferredCallerLockGrammar.Free program->Valid(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)program).
Proof. intro Typed;exists SourceDeferredCallerLockGrammar.Free;split;[exact Typed|left;reflexivity]. Qed.
End Payload.
End SourceSchedulerQueueActorMutexProtocol.
Print Assumptions SourceSchedulerQueueActorMutexProtocol.rebase.
