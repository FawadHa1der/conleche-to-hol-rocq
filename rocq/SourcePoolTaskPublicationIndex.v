(** A published worker's index is obtained from its actual checker call,
    via the reference and task execution projections. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving
 SourceDiagnosticPoolTaskCollected SourceDiagnosticPoolReferenceRefinement SourceDiagnosticPoolReferenceFrames SourceDiagnosticPoolRows.
Unset Implicit Arguments.
Module SourcePoolTaskPublicationIndex.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module R:=SourceDiagnosticPoolRows.
Theorem published core fe pcs count state w worker k observed result:
 B.Runs core fe pcs(B.initial count(length pcs))state->
 nth_error(Q.workers(B.pool state))w=Some worker->Q.control worker=Q.Plain(P.Published k observed result)->
 exists pc,nth_error pcs k=Some pc.
Proof.
 intros Run Worker Control.
 pose proof(SourceDiagnosticPoolTaskCollected.runs_pool _ _ _ _ _ Run)as References.
 pose proof(SourceDiagnosticPoolReferenceRefinement.runs _ _ _ _ _ References
   (SourceDiagnosticPoolReferenceFrames.initial_good count(length pcs)))as Projected.
 cbn[B.initial B.pool]in Projected;rewrite Q.project_initial in Projected.
 pose proof(R.runs_good _ _ _ _ _ Projected(R.initial_good _ _ _ count))as Rows.
 destruct(R.worker_at _ _ _ _ _ _ Rows(Q.project_at _ _ _ Worker))as[_ Pending].
 cbn[Q.projectWorker P.phase]in Pending;rewrite Control in Pending.
 destruct Pending as[pc[Pc _]];exists pc;exact Pc.
Qed.
End SourcePoolTaskPublicationIndex.
Print Assumptions SourcePoolTaskPublicationIndex.published.
