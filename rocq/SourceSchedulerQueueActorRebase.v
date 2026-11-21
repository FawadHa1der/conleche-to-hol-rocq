(** Private caller obligations survive a new shared state whenever that
    caller's reference phases are preserved. A pending lock additionally
    preserves its acquiring phase; these conditions are established from
    the selected other actor's actual primitive operation. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerActorQuiet SourceSchedulerCallerQuiet
 SourceSchedulerDeferredCallerState SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller
 SourceSchedulerDeferredLockCaller SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceSchedulerDeferredLock
 SourceSchedulerMutex SourceTypedRefProtocol SourceSchedulerFramedEntry.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorRebase.
Section Payload.
Context(V:Type)(who:nat).
Definition Phases(s out:SourceSchedulerRawDeferredState.State V):=
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))who /\
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))who.
Theorem references s out:SourceSchedulerFramedEntry.refs V s out->Phases s out.
Proof. intros[T C];split;[rewrite T|rewrite C];reflexivity. Qed.
Definition Acquiring s:=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))who=SourceSchedulerMutex.Acquiring.
Theorem quiet s out:Phases(SourceSchedulerDeferredCallerState.shared V s)out->
 SourceSchedulerActorQuiet.Valid V who s->SourceSchedulerActorQuiet.Valid V who(SourceSchedulerQueueActorState.rebase V s out).
Proof.
 intros[T C][BeforeTree BeforeCount].
 destruct s as[original program|[original control]|[original control]|[original control]|[original control]];try destruct control.
 all: cbv beta iota zeta delta [SourceSchedulerQueueActorState.rebase SourceSchedulerQueueActorState.local SourceSchedulerQueueActorState.assemble SourceSchedulerActorQuiet.Valid SourceSchedulerActorQuiet.TreeReady SourceSchedulerActorQuiet.CountReady SourceSchedulerCallerQuiet.Tree SourceSchedulerCallerQuiet.Read SourceSchedulerCallerQuiet.Count SourceSchedulerActorQuiet.treePhase SourceSchedulerActorQuiet.countPhase SourceSchedulerDeferredCallerState.shared SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared] in *.
 all: split;try exact I;try(rewrite T;exact BeforeTree);try(rewrite C;exact BeforeCount).
Qed.
Theorem valid hash base gate ds jobs s out:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out->Phases(SourceSchedulerDeferredCallerState.shared V s)out->
 (Acquiring(SourceSchedulerDeferredCallerState.shared V s)->Acquiring out)->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs(SourceSchedulerQueueActorState.rebase V s out).
Proof.
 intros New[T C]Mutex Before;destruct s as[original program|[original control]|[original control]|[original control]|[original control]].
 - exact New.
 - destruct Before as[Shared Local];destruct control;split;[exact New|exact I|exact New|].
   cbv beta iota zeta delta [SourceSchedulerQueueActorState.rebase SourceSchedulerQueueActorState.local SourceSchedulerQueueActorState.assemble SourceSchedulerDeferredCallerState.Valid SourceSchedulerCountReadCaller.Valid SourceSchedulerTreeModifyCaller.Valid SourceSchedulerCountModifyCaller.Valid SourceSchedulerDeferredLockCaller.Valid SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared SourceSchedulerDeferredLockCaller.phase] in *;rewrite C;exact Local.
 - destruct Before as[Shared Local];destruct control;split;try exact New;try exact I.
   all: cbv beta iota zeta delta [SourceSchedulerQueueActorState.rebase SourceSchedulerQueueActorState.local SourceSchedulerQueueActorState.assemble SourceSchedulerDeferredCallerState.Valid SourceSchedulerCountReadCaller.Valid SourceSchedulerTreeModifyCaller.Valid SourceSchedulerCountModifyCaller.Valid SourceSchedulerDeferredLockCaller.Valid SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared SourceSchedulerDeferredLockCaller.phase] in *;rewrite T;exact Local.
 - destruct Before as[Shared Local];destruct control;split;[exact New|exact I|exact New|].
   cbv beta iota zeta delta [SourceSchedulerQueueActorState.rebase SourceSchedulerQueueActorState.local SourceSchedulerQueueActorState.assemble SourceSchedulerDeferredCallerState.Valid SourceSchedulerCountReadCaller.Valid SourceSchedulerTreeModifyCaller.Valid SourceSchedulerCountModifyCaller.Valid SourceSchedulerDeferredLockCaller.Valid SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared SourceSchedulerDeferredLockCaller.phase] in *;rewrite C;exact Local.
 - destruct Before as[Shared Local];destruct control;split;[exact New|exact I|exact New|].
   cbv beta iota zeta delta [SourceSchedulerQueueActorState.rebase SourceSchedulerQueueActorState.local SourceSchedulerQueueActorState.assemble SourceSchedulerDeferredCallerState.Valid SourceSchedulerCountReadCaller.Valid SourceSchedulerTreeModifyCaller.Valid SourceSchedulerCountModifyCaller.Valid SourceSchedulerDeferredLockCaller.Valid SourceSchedulerCountReadCaller.control SourceSchedulerCountReadCaller.shared SourceSchedulerTreeModifyCaller.control SourceSchedulerTreeModifyCaller.shared SourceSchedulerCountModifyCaller.control SourceSchedulerCountModifyCaller.shared SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared SourceSchedulerDeferredLockCaller.phase] in *;apply Mutex;exact Local.
Qed.
End Payload.
End SourceSchedulerQueueActorRebase.
Print Assumptions SourceSchedulerQueueActorRebase.quiet.
Print Assumptions SourceSchedulerQueueActorRebase.valid.
