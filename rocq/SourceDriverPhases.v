(** Exact normal value-control of checkDeclsIO's lane selection. jobs<=1
    executes the serial install/indexed check loop; the other lane uses
    max 1 jobs prediction partitions and the concrete check-pool tasks. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex CachedInstallDriver SourceRecordInstall SourceConstructedPool
 SourceParallelPool SourceReferencePool SourceSerialCheckLoop SourceTaskPool SourceComputedReferencePool SourceScheduledPool.
Unset Implicit Arguments.
Module SourceDriverPhases.
Definition serial mode fuel pins ds:option(SourceParallelPool.Failure+Env):=
 match CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial with
 |inl error=>Some(inl(SourceParallelPool.CheckFailure error))
 |inr p=>option_map(SourceReferencePool.verdict(CachedInstallDriver.environment p))
   (SourceSerialCheckLoop.run mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p))end.
Definition run mode fuel pins missing ds hash jobs:=if jobs<=?1 then serial mode fuel pins ds
 else SourceTaskPool.executed mode fuel pins missing ds hash(Nat.max 1 jobs)jobs.
Theorem serial_exact mode fuel pins ds:serial mode fuel pins ds=
 Some(SourceConstructedPool.checkResult(CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds)).
Proof.
 unfold serial,CachedInstallDriver.checkDecls.
 destruct(CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial)as[error|p];[reflexivity|].
 rewrite SourceSerialCheckLoop.exact;destruct(CachedPending.CachedPending.walk mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p));reflexivity.
Qed.
Theorem exact mode fuel pins missing ds hash jobs:run mode fuel pins missing ds hash jobs=
 Some(SourceConstructedPool.checkResult(CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds)).
Proof.
 unfold run;destruct(jobs<=?1);[apply serial_exact|].
 rewrite SourceTaskPool.exact,SourceComputedReferencePool.exact,SourceScheduledPool.exact;[reflexivity|pose proof(Nat.le_max_l 1 jobs);lia].
Qed.
Theorem scheduled mode fuel pins missing ds hash jobs:run mode fuel pins missing ds hash jobs=
 Some(SourceScheduledPool.executed mode fuel pins missing ds hash(Nat.max 1 jobs)jobs).
Proof. rewrite exact,SourceScheduledPool.exact;[reflexivity|pose proof(Nat.le_max_l 1 jobs);lia]. Qed.
End SourceDriverPhases.
Print Assumptions SourceDriverPhases.exact.
