(** Computed phase A followed by the actual task coordinator's finite
    normal spawn/worker/wait execution and ordered result collection. *)
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver SourceParallelCommit SourceParallelPool
 SourceConstructedParallel SourceComputedReferencePool SourceReferencePool SourcePoolTaskExecute.
Unset Implicit Arguments.
Module SourceTaskPool.
Definition executed mode fuel pins missing ds hash parts jobs:option(SourceParallelPool.Failure+Env):=
 match SourceConstructedParallel.run mode fuel pins missing ds hash parts with
 |SourceParallelCommit.Mispredicted k i why=>Some(inl(SourceParallelPool.PredictionFailure k i why))
 |SourceParallelCommit.Verdict(inl error)=>Some(inl(SourceParallelPool.CheckFailure error))
 |SourceParallelCommit.Verdict(inr p)=>option_map(SourceReferencePool.verdict(CachedInstallDriver.environment p))
   (SourcePoolTaskExecute.run mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)jobs)end.
Theorem exact mode fuel pins missing ds hash parts jobs:
 executed mode fuel pins missing ds hash parts jobs=Some(SourceComputedReferencePool.executed mode fuel pins missing ds hash parts jobs).
Proof.
 unfold executed,SourceComputedReferencePool.executed.
 destruct(SourceConstructedParallel.run mode fuel pins missing ds hash parts)as[[error|p]|k i why];try reflexivity.
 rewrite SourcePoolTaskExecute.references;reflexivity.
Qed.
End SourceTaskPool.
Print Assumptions SourceTaskPool.exact.
