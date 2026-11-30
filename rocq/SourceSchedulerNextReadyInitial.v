(** All source nextReady callers initially have available cursor and
    dependency references, an empty local block, and a free queue phase.
    These are consequences of the real initialized shared arrays. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCounterArrayCalls SourceSchedulerCounterCells
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCursorClaim SourceSchedulerQueueActorCursorEntry
 SourceSchedulerLocalCursor SourceSchedulerGlobalReady SourceSchedulerQueueActorState
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerMutex SourceDeferredCallerProgram SourceDeferredCallerLockGrammar.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyInitial.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Claim:=SourceSchedulerQueueActorCursorClaim.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Theorem cells who values key cell:nth_error(SourceSchedulerCounterArrayCalls.initial values)key=Some cell->RE.Available who cell.
Proof.
 unfold SourceSchedulerCounterArrayCalls.initial;rewrite nth_error_map.
 destruct(nth_error values key)as[value|];try discriminate;intro At;injection At as Equal;subst cell;left;reflexivity.
Qed.
Section Payload.
Context(V:Type).
Definition initial hash base gate ds jobs:=AS.initial V hash base gate ds jobs(fun _=>SourceDeferredCallerProgram.Return None).
Theorem initialized hash base gate ds jobs:AM.Valid V hash base gate ds jobs(initial hash base gate ds jobs).
Proof. apply AM.initialized;intro who;apply SourceDeferredCallerLockGrammar.returned. Qed.
Theorem counters hash base gate ds jobs who:RE.Ready V who(initial hash base gate ds jobs).
Proof.
 intros key cell At;apply(cells who(SourceSchedulerGlobalReady.values hash base gate ds)key cell);exact At.
Qed.
Theorem cursor hash base gate ds jobs who:Claim.Available V who(initial hash base gate ds jobs).
Proof. left;reflexivity. Qed.
Theorem free hash base gate ds jobs who:AC.Free V who(initial hash base gate ds jobs).
Proof. left;reflexivity. Qed.
Theorem block hash base gate ds jobs who:SourceSchedulerLocalCursor.blocks(CE.cursor V(initial hash base gate ds jobs))who=(0,0).
Proof. reflexivity. Qed.
Theorem mutex_free hash base gate ds jobs:SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(AS.shared V(initial hash base gate ds jobs)))=None.
Proof. reflexivity. Qed.
End Payload.
End SourceSchedulerNextReadyInitial.
Print Assumptions SourceSchedulerNextReadyInitial.initialized.
Print Assumptions SourceSchedulerNextReadyInitial.counters.
