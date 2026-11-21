(** Construct a complete progress-enabled pool run from the actual
    computed worker/task execution. No successful monitored schedule is
    assumed. Clock replies are chosen as zero, and writes succeed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolTimedCanonical SourcePoolTimedTaskExecution
 SourcePoolTimedSchedule SourcePoolTimedInvariant SourcePoolMonitoredTimedExecution SourcePoolMonitoredReady SourcePoolMonitoredSchedule
 SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolTaskExecute SourceDiagnosticExecutable
 CachedScheduledChecks SourcePoolWaitIO.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredTaskExecution.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module R:=SourcePoolMonitoredReady.
Module A:=SourcePoolMonitoredSchedule.
Module E:=SourceDiagnosticPoolTaskExecute.
Theorem complete mode fe pcs jobs stride t0:
 exists out events rep result,
 M.Runs(SourceDiagnosticExecutable.core mode)fe pcs stride t0
   (M.initial stride(CachedScheduledChecks.count jobs(length pcs))(length pcs))events out /\
 M.finish pcs out=Some(rep,result) /\ R.Good out.
Proof.
 set(count:=CachedScheduledChecks.count jobs(length pcs)).
 set(initial:=M.initial stride count(length pcs)).
 set(started:=T.mkState(B.initial count(length pcs))(T.locals(T.initial count(length pcs)))(T.Running 0)).
 destruct(SourcePoolTimedTaskExecution.runs _ _ _ _ _(E.trace mode fe pcs jobs)started 0
   eq_refl eq_refl(SourcePoolTimedCanonical.initial count(length pcs)))
 as[finalTimed[workerTrace[Workers[Tasks[Canonical Phase]]]]].
 assert(Start:T.step(SourceDiagnosticExecutable.core mode)fe pcs(T.Start 0)(M.timed initial)=Some started)by reflexivity.
 pose proof(SourcePoolTimedSchedule.trans _ _ _ _ _ _ _ _
   (SourcePoolTimedSchedule.one _ _ _ _ _ _ Start)Workers)as TimedRun.
 destruct(SourcePoolMonitoredTimedExecution.runs _ _ _ stride t0 count _ _ _ TimedRun initial eq_refl
   (R.initial stride count(length pcs))(SourcePoolTimedInvariant.initial count(length pcs))(B.refl _ _ _ _))
 as[checked[events[Run[Timed Good]]]].
 assert(Running:T.phase(M.timed checked)=T.Running 0)by(rewrite Timed;exact Phase).
 assert(Guard:(B.waiting(T.tasks(M.timed checked))&&
   (B.joined(T.tasks(M.timed checked))=?length(Q.workers(B.pool(T.tasks(M.timed checked))))))=true).
 {pose proof(E.complete mode fe pcs jobs)as Finished;unfold E.run in Finished.
  rewrite Timed,Tasks;unfold B.finish in Finished.
  destruct(B.waiting(E.state mode fe pcs jobs)&&
    (B.joined(E.state mode fe pcs jobs)=?length(Q.workers(B.pool(E.state mode fe pcs jobs)))));[reflexivity|discriminate]. }
 set(out:=M.withTimed checked(T.mkState(T.tasks(M.timed checked))(T.locals(M.timed checked))(T.Ended 0 0))).
 assert(End:M.step(SourceDiagnosticExecutable.core mode)fe pcs stride t0(M.EndTime 0)checked=
   Some(out,T.events(T.End 0))).
 {unfold M.step;rewrite Running;unfold M.clock,M.endTime;rewrite Running,Guard;reflexivity. }
 exists out,(events++T.events(T.End 0)).
 eexists;eexists;split;[exact(A.trans _ _ _ _ _ _ _ _ _ _ Run(A.one _ _ _ _ _ _ _ _ _ End))|].
 split;[reflexivity|].
 pose proof Good as Parts;destruct Parts as[All[Size[Counter[Unlocked Healthy]]]].
 apply(R.frame checked out);assumption||reflexivity.
Qed.
End SourcePoolMonitoredTaskExecution.
Print Assumptions SourcePoolMonitoredTaskExecution.complete.
