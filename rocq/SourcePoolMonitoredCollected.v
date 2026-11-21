(** Full rich result equality for the monitored pool, including progress
    reporting and ordered worker IO failures. Every healthy completed run
    projects to the actual checker pool and uses its actual gathered rows. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolMonitoredFailure SourcePoolMonitoredProjection
 SourcePoolMonitoredRows SourcePoolMonitoredFinalized SourcePoolTimedTasks SourcePoolWaitResults SourcePoolWaitIO
 SourceDiagnosticPoolTasks SourceDiagnosticFullPool SourceDiagnosticExecutable SourceDiagnosticCheckFold SourceDriverDiagnostic.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredCollected.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module W:=SourcePoolWaitResults.
Module D:=SourceDriverDiagnostic.
Theorem normal mode fe pcs count stride t0 events out rep result:0<count->
 M.Runs(SourceDiagnosticExecutable.core mode)fe pcs stride t0(M.initial stride count(length pcs))events out->
 M.finish pcs out=Some(rep,result)->W.failure(M.waited out)=None->
 result=D.fromCheck(SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs).
Proof.
 intros Positive Run Finish Healthy.
 pose proof(SourcePoolMonitoredProjection.runs _ _ _ _ _ _ _ _ Run Healthy)as BaseRun.
 pose proof(SourcePoolMonitoredRows.runs _ _ _ _ _ _ _ _ Run(SourcePoolMonitoredRows.initial stride count(length pcs)))as Align.
 pose proof(SourcePoolMonitoredFinalized.runs _ _ _ _ _ _ _ _ Run(SourcePoolMonitoredFinalized.initial stride count(length pcs)))as Finalized.
 unfold M.finish in Finish;destruct(T.phase(M.timed out))as[|started|started ended]eqn:Phase;try discriminate.
 assert(Value:result=SourcePoolWaitIO.verdict pcs(M.waited out))by(inversion Finish;reflexivity).
 pose proof(Finalized started ended Phase)as Guard;unfold SourcePoolMonitoredFinalized.Guard in Guard.
 assert(Exists:exists rich,B.finish pcs(T.tasks(M.timed out))=Some rich).
 {unfold B.finish;rewrite Guard;eexists;reflexivity. }
 destruct Exists as[rich CoreFinish].
 pose proof(SourceDiagnosticFullPool.exact mode fe pcs count(T.tasks(M.timed out))rich Positive BaseRun CoreFinish)as Exact.
 unfold B.finish in CoreFinish;rewrite Guard in CoreFinish;injection CoreFinish as Collected.
 rewrite Value;unfold SourcePoolWaitIO.verdict;rewrite Healthy.
 unfold SourcePoolMonitoredRows.Aligned in Align;rewrite Align,Collected,Exact;reflexivity.
Qed.
Theorem accepted mode fe pcs count stride t0 events out rep:0<count->
 M.Runs(SourceDiagnosticExecutable.core mode)fe pcs stride t0(M.initial stride count(length pcs))events out->
 M.finish pcs out=Some(rep,inr tt)->
 SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs=inr tt.
Proof.
 intros Positive Run Finish;apply D.accepted;symmetry.
 exact(normal mode fe pcs count stride t0 events out rep(inr tt)Positive Run Finish
   (SourcePoolMonitoredFailure.accepted pcs out rep Finish)).
Qed.
Theorem failed pcs out rep result error:W.failure(M.waited out)=Some error->M.finish pcs out=Some(rep,result)->
 result=inl(SourcePoolWaitIO.workerFailure error) /\ D.code(SourcePoolWaitIO.workerFailure error)=3.
Proof.
 intros Failure Finish;unfold M.finish in Finish;destruct(T.phase(M.timed out));try discriminate.
 unfold SourcePoolWaitIO.verdict in Finish;rewrite Failure in Finish;inversion Finish;split;reflexivity.
Qed.
End SourcePoolMonitoredCollected.
Print Assumptions SourcePoolMonitoredCollected.normal.
Print Assumptions SourcePoolMonitoredCollected.accepted.
Print Assumptions SourcePoolMonitoredCollected.failed.
