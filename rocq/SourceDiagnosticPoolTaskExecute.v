(** Computed normal execution of checkPool: spawn actual worker handles,
    execute their concrete reference operations, wait in spawn order, then
    merge the returned rows and collect the first serial failure. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolTaskInvariant SourceDiagnosticPoolTaskSpawn SourceDiagnosticPoolTaskWait
 SourceDiagnosticFullPool SourceDiagnosticReferenceChecks CachedScheduledChecks SourceDiagnosticPoolReferences CachedPending SourceDiagnosticExecutable SourceDiagnosticCheckFold.
Unset Implicit Arguments.
Module SourceDiagnosticPoolTaskExecute.
Module T:=SourceDiagnosticPoolTasks.
Module P:=SourceDiagnosticPoolReferences.
Definition before mode fe pcs jobs:=SourceDiagnosticPoolTaskSpawn.ready(SourceDiagnosticReferenceChecks.state mode fe pcs jobs).
Definition state mode fe pcs jobs:=SourceDiagnosticPoolTaskWait.drain
 (length(P.workers(SourceDiagnosticReferenceChecks.state mode fe pcs jobs)))(before mode fe pcs jobs).
Definition run mode fe pcs jobs:=T.finish pcs(state mode fe pcs jobs).
Theorem prepared mode fe pcs jobs:T.Runs(SourceDiagnosticExecutable.core mode)fe pcs
 (T.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))(before mode fe pcs jobs).
Proof.
 eapply SourceDiagnosticPoolTaskSpawn.trans;[apply SourceDiagnosticPoolTaskSpawn.spawned|apply SourceDiagnosticPoolTaskSpawn.workers].
 exact(proj1(SourceDiagnosticReferenceChecks.execution mode fe pcs jobs)).
Qed.
Theorem trace mode fe pcs jobs:T.Runs(SourceDiagnosticExecutable.core mode)fe pcs
 (T.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))(state mode fe pcs jobs).
Proof. eapply SourceDiagnosticPoolTaskSpawn.trans;[apply prepared|apply SourceDiagnosticPoolTaskWait.trace]. Qed.
Theorem complete mode fe pcs jobs:run mode fe pcs jobs=Some(SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs).
Proof.
 pose proof(SourceDiagnosticPoolTaskInvariant.runs(SourceDiagnosticExecutable.core mode)fe pcs _ _(prepared mode fe pcs jobs)
  (SourceDiagnosticPoolTaskInvariant.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs)))as GoodReady.
 destruct(SourceDiagnosticPoolTaskWait.finishes pcs(length(P.workers(SourceDiagnosticReferenceChecks.state mode fe pcs jobs)))
  (before mode fe pcs jobs)GoodReady eq_refl(proj2(SourceDiagnosticReferenceChecks.execution mode fe pcs jobs))ltac:(cbn[before SourceDiagnosticPoolTaskSpawn.ready T.pool T.joined];lia))as[result Finish].
 pose proof(SourceDiagnosticFullPool.exact mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
  (state mode fe pcs jobs)result(CachedScheduledChecks.positive jobs(length pcs))(trace mode fe pcs jobs)Finish)as Exact.
 unfold run,state;rewrite Finish,Exact;reflexivity.
Qed.
Theorem references mode fe pcs jobs:run mode fe pcs jobs=Some(SourceDiagnosticReferenceChecks.check mode fe pcs jobs).
Proof. rewrite complete,SourceDiagnosticReferenceChecks.exact;reflexivity. Qed.
End SourceDiagnosticPoolTaskExecute.
Print Assumptions SourceDiagnosticPoolTaskExecute.trace.
Print Assumptions SourceDiagnosticPoolTaskExecute.complete.
