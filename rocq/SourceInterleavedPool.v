(** The finer check-pool control composes with computed phase-A slots. *)
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver SourceParallelCommit SourceParallelPool
 SourceConstructedParallel SourceScheduledPool CachedInterleavedChecks.
Unset Implicit Arguments.
Module SourceInterleavedPool.
Definition executed mode fuel pins missing ds hash parts jobs:SourceParallelPool.Failure+Env:=
 match SourceConstructedParallel.run mode fuel pins missing ds hash parts with
 |SourceParallelCommit.Mispredicted k i why=>inl(SourceParallelPool.PredictionFailure k i why)
 |SourceParallelCommit.Verdict(inl error)=>inl(SourceParallelPool.CheckFailure error)
 |SourceParallelCommit.Verdict(inr p)=>match CachedInterleavedChecks.check mode(CachedInstallDriver.environment p)
   (CachedInstallDriver.pendingChecks p)jobs with
   |inl error=>inl(SourceParallelPool.CheckFailure error)
   |inr _=>inr(SourceIndex.environment(CachedInstallDriver.environment p))end end.
Theorem exact mode fuel pins missing ds hash parts jobs:
 executed mode fuel pins missing ds hash parts jobs=SourceScheduledPool.executed mode fuel pins missing ds hash parts jobs.
Proof.
 unfold executed,SourceScheduledPool.executed.
 destruct(SourceConstructedParallel.run mode fuel pins missing ds hash parts)as[[error|p]|k i why];try reflexivity.
 rewrite CachedInterleavedChecks.scheduled;reflexivity.
Qed.
End SourceInterleavedPool.
Print Assumptions SourceInterleavedPool.exact.
