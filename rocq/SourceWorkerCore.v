(** The actual deferred worker reads now drive the same complete cached
    core as the serial view. Equalities include failure and successor state. *)
From ConLeche Require Import Syntax SourceIndex CachedState CachedCoreCalls CachedExecutable CachedPointwise CachedViewKnot
 SourceDeferredView SourceWorkerView SourceBaseInsert SourceBaseBuilder SourceBuiltCommit SourceIndexTwin.
Unset Implicit Arguments.
Module SourceWorkerCore.
Theorem knot hash B slots fe:SourceDeferredView.Agrees hash B slots fe->forall mode fuel,
 CachedPointwise.Calls(CachedExecutable.knot mode(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))fuel)
 (CachedExecutable.knot mode fe fuel).
Proof.
 intros Agree mode fuel;destruct(SourceWorkerView.agrees hash B slots fe Agree)as[Read[Raw Table]].
 apply CachedViewKnot.knot;assumption.
Qed.
Theorem built predicted offs buckets shards hash slots deltas out:
 SourceBuiltCommit.commits predicted offs buckets shards hash slots deltas(SourceIndex.make Env_empty)=Some out->
 forall mode fuel,CachedPointwise.Calls
 (CachedExecutable.knot mode(SourceWorkerView.make hash(SourceBaseBuilder.buildBase predicted offs buckets shards)slots(SourceIndex.visibleBelow out))fuel)
 (CachedExecutable.knot mode out fuel).
Proof.
 intros Accepted mode fuel;pose proof(SourceBuiltCommit.executable_view predicted offs buckets shards hash slots deltas out Accepted)as Twin.
 apply CachedViewKnot.knot;[exact(SourceIndexTwin.find _ _ Twin)|exact(SourceIndexTwin.table _ _ Twin)].
Qed.
End SourceWorkerCore.
Print Assumptions SourceWorkerCore.knot.
Print Assumptions SourceWorkerCore.built.
