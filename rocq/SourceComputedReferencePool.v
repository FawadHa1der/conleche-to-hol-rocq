(** A computed phase-A/phase-B execution supplies a normally completed run
    of the source pool with concrete reference operations. *)
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver SourceParallelCommit SourceParallelPool
 SourceConstructedParallel SourceScheduledPool SourceReferencePool CachedReferenceChecks.
Unset Implicit Arguments.
Module SourceComputedReferencePool.
Definition executed mode fuel pins missing ds hash parts jobs:SourceParallelPool.Failure+Env:=
 match SourceConstructedParallel.run mode fuel pins missing ds hash parts with
 |SourceParallelCommit.Mispredicted k i why=>inl(SourceParallelPool.PredictionFailure k i why)
 |SourceParallelCommit.Verdict(inl error)=>inl(SourceParallelPool.CheckFailure error)
 |SourceParallelCommit.Verdict(inr p)=>SourceReferencePool.verdict(CachedInstallDriver.environment p)
   (CachedReferenceChecks.check mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)jobs)end.
Theorem execution mode fuel pins missing ds hash parts jobs:
 SourceReferencePool.run mode fuel pins missing ds hash parts jobs(executed mode fuel pins missing ds hash parts jobs).
Proof.
 unfold executed,SourceReferencePool.run.
 destruct(SourceConstructedParallel.run mode fuel pins missing ds hash parts)as[[error|p]|k i why];try reflexivity.
 exists(CachedReferenceChecks.state mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)jobs).
 destruct(CachedReferenceChecks.execution mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)jobs)as[Trace Finished].
 split;[exact Trace|split;[exact Finished|reflexivity]].
Qed.
Theorem exact mode fuel pins missing ds hash parts jobs:
 executed mode fuel pins missing ds hash parts jobs=SourceScheduledPool.executed mode fuel pins missing ds hash parts jobs.
Proof. symmetry;apply SourceReferencePool.exact,execution. Qed.
End SourceComputedReferencePool.
Print Assumptions SourceComputedReferencePool.execution.
Print Assumptions SourceComputedReferencePool.exact.
