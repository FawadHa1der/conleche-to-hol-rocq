(** Primitive thread identities are distinct from source live-array
    indices. With progress disabled every live access is skipped, so
    worker identities start at one and the helper uses zero. With progress
    enabled, workers use their array indices and the helper uses jobs.
    This allocation is to be used by the source task-launch projection. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseCommitInitial SourcePromiseCommitState SourcePromiseSelfTimed
 SourceLiveReferenceInitial SourceParallelInstallTiming SourceParallelWorkerInitial.
Unset Implicit Arguments.
Module SourceParallelActorIdentity.
Definition worker stride index:=if 0<?stride then index else S index.
Definition helper stride jobs:=if 0<?stride then jobs else 0.
Theorem injective stride left right:worker stride left=worker stride right->left=right.
Proof. unfold worker;destruct(0<?stride);lia. Qed.
Theorem separate stride jobs index:index<jobs->worker stride index<>helper stride jobs.
Proof. unfold worker,helper;destruct(0<?stride);lia. Qed.
Theorem helper_index ds hash base gate jobs stride:
 SourcePromiseSelfTimed.caller(SourcePromiseCommitState.live(SourcePromiseCommitInitial.initial ds hash base gate jobs stride))=helper stride jobs.
Proof. apply SourcePromiseCommitInitial.caller. Qed.
Theorem live_index stride jobs index:
 SourceParallelInstallTiming.enabled(SourceLiveReferenceInitial.initial(SourcePromiseCommitInitial.liveSize stride jobs))=true->
 worker stride index=index.
Proof.
 rewrite SourceLiveReferenceInitial.guard;unfold SourcePromiseCommitInitial.liveSize,worker.
 destruct(0<?stride);[reflexivity|discriminate].
Qed.
Theorem initial_worker ds hash base gate jobs stride index:
 SourceParallelWorkerReady.SourceParallelWorkerReady.Ready ds hash base gate jobs(worker stride index)
 (SourceParallelWorkerInitial.initial ds hash base gate jobs)(@SourceTypedRefProtocol.SourceTypedRefProtocol.initial bool unit false).
Proof. apply SourceParallelWorkerInitial.initialized. Qed.
End SourceParallelActorIdentity.
