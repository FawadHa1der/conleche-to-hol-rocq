(** Computed normal execution of checkPool: spawn actual worker handles,
    execute their concrete reference operations, wait in spawn order, then
    merge the returned rows and collect the first serial failure. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SourcePoolTasks SourcePoolTaskInvariant SourcePoolTaskSpawn SourcePoolTaskWait
 SourcePoolTaskCollected CachedReferenceChecks CachedScheduledChecks CachedPoolReferences CachedPending.
Unset Implicit Arguments.
Module SourcePoolTaskExecute.
Module T:=SourcePoolTasks.
Module P:=CachedPoolReferences.
Definition before mode fe pcs jobs:=SourcePoolTaskSpawn.ready(CachedReferenceChecks.state mode fe pcs jobs).
Definition state mode fe pcs jobs:=SourcePoolTaskWait.drain
 (length(P.workers(CachedReferenceChecks.state mode fe pcs jobs)))(before mode fe pcs jobs).
Definition run mode fe pcs jobs:=T.finish pcs(state mode fe pcs jobs).
Theorem prepared mode fe pcs jobs:T.Runs mode fe pcs
 (T.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))(before mode fe pcs jobs).
Proof.
 eapply SourcePoolTaskSpawn.trans;[apply SourcePoolTaskSpawn.spawned|apply SourcePoolTaskSpawn.workers].
 exact(proj1(CachedReferenceChecks.execution mode fe pcs jobs)).
Qed.
Theorem trace mode fe pcs jobs:T.Runs mode fe pcs
 (T.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))(state mode fe pcs jobs).
Proof. eapply SourcePoolTaskSpawn.trans;[apply prepared|apply SourcePoolTaskWait.trace]. Qed.
Theorem complete mode fe pcs jobs:run mode fe pcs jobs=Some(CachedPending.walk mode fe pcs).
Proof.
 pose proof(SourcePoolTaskInvariant.runs mode fe pcs _ _(prepared mode fe pcs jobs)
  (SourcePoolTaskInvariant.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs)))as GoodReady.
 destruct(SourcePoolTaskWait.finishes pcs(length(P.workers(CachedReferenceChecks.state mode fe pcs jobs)))
  (before mode fe pcs jobs)GoodReady eq_refl(proj2(CachedReferenceChecks.execution mode fe pcs jobs))ltac:(cbn[before SourcePoolTaskSpawn.ready T.pool T.joined];lia))as[result Finish].
 pose proof(SourcePoolTaskCollected.exact mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
  (state mode fe pcs jobs)result(CachedScheduledChecks.positive jobs(length pcs))(trace mode fe pcs jobs)Finish)as Exact.
 unfold run,state;rewrite Finish,Exact;reflexivity.
Qed.
Theorem references mode fe pcs jobs:run mode fe pcs jobs=Some(CachedReferenceChecks.check mode fe pcs jobs).
Proof. rewrite complete,CachedReferenceChecks.exact;reflexivity. Qed.
End SourcePoolTaskExecute.
Print Assumptions SourcePoolTaskExecute.trace.
Print Assumptions SourcePoolTaskExecute.complete.
