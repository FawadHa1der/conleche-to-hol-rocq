(** A complete typed IO execution is constructed for every actual checker
    input and progress stride. Acceptance is equivalent to the actual
    serial checker result; no successful pool schedule is a premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolMonitoredTaskExecution SourcePoolMonitoredReady
 SourcePoolMonitoredReplay SourcePoolMonitoredResults SourcePoolMonitoredCollected SourcePoolWaitResults
 SourceDiagnosticExecutable SourceDiagnosticCheckFold SourceDriverDiagnostic CachedScheduledChecks SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredIOExecution.
Module M:=SourcePoolMonitoredTasks.
Module R:=SourcePoolMonitoredResults.
Module D:=SourceDriverDiagnostic.
Theorem complete mode fe pcs jobs stride t0:
 exists choices trace rep,Runs(R.check mode fe pcs jobs stride t0 choices)trace
   (Normal(Some(rep,D.fromCheck(SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs)))).
Proof.
 destruct(SourcePoolMonitoredTaskExecution.complete mode fe pcs jobs stride t0)
 as[out[events[rep[result[Run[Finished Good]]]]]].
 assert(Healthy:SourcePoolWaitResults.failure(M.waited out)=None)by(exact(proj2(proj2(proj2(proj2 Good))))).
 pose proof(SourcePoolMonitoredCollected.normal mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
   stride t0 events out rep result(CachedScheduledChecks.positive jobs(length pcs))Run Finished Healthy)as Exact.
 destruct(SourcePoolMonitoredReplay.replay _ _ _ _ _ _ _ _ Run)as[choices Execution].
 exists choices,events,rep;unfold R.check;rewrite <-(app_nil_r events).
 eapply bind_normal;[exact Execution|cbn;rewrite Finished,Exact;constructor].
Qed.
Theorem accepts_iff mode fe pcs jobs stride t0:
 SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs=inr tt <->
 exists choices trace rep,Runs(R.check mode fe pcs jobs stride t0 choices)trace(Normal(Some(rep,inr tt))).
Proof.
 split.
 - intro Accepted;destruct(complete mode fe pcs jobs stride t0)as[choices[trace[rep Run]]].
   rewrite Accepted in Run;exists choices,trace,rep;exact Run.
 - intros[choices[trace[rep Run]]];exact(R.accepted _ _ _ _ _ _ _ _ _ Run).
Qed.
End SourcePoolMonitoredIOExecution.
Print Assumptions SourcePoolMonitoredIOExecution.complete.
Print Assumptions SourcePoolMonitoredIOExecution.accepts_iff.
