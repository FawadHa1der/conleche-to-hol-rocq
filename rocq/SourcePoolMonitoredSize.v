(** The actual monitored pool retains the allocated worker count, including
    histories with worker IO failure. No healthy-final-result premise is used. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolStatsChanges SourcePoolMonitoredStatsChanges
 SourcePoolMonitoredStats SourcePoolTimedResults.
Unset Implicit Arguments.
Module SourcePoolMonitoredSize.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module S:=SourcePoolStatsChanges.
Lemma change w sample s:length(S.change w sample s)=length(S.stats s).
Proof. unfold S.change;destruct(nth_error(S.stats s)w);[apply ExportRoundsSet.ExportRoundsSet.size|reflexivity]. Qed.
Theorem step core fe pcs stride t0 action s out events:
 M.step core fe pcs stride t0 action s=Some(out,events)->length(S.stats(M.timed out))=length(S.stats(M.timed s)).
Proof.
 intro Run;rewrite(SourcePoolMonitoredStatsChanges.step _ _ _ _ _ _ _ _ _ Run).
 destruct action;cbn[SourcePoolMonitoredStatsChanges.result];try reflexivity.
 destruct(S.samples w(M.timed s));[apply change|reflexivity].
Qed.
Theorem runs core fe pcs stride t0 s events out:M.Runs core fe pcs stride t0 s events out->
 length(S.stats(M.timed out))=length(S.stats(M.timed s)).
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;exact(step _ _ _ _ _ _ _ _ _ H)]. Qed.
Theorem workers core fe pcs stride t0 count n events out:
 M.Runs core fe pcs stride t0(M.initial stride count n)events out->
 length(M.Q.workers(M.B.pool(T.tasks(M.timed out))))=count.
Proof.
 intro Run;pose proof(runs _ _ _ _ _ _ _ _ Run)as Size.
 unfold S.stats in Size;rewrite !length_map in Size.
 rewrite <-(SourcePoolTimedResults.balanced_size _ (SourcePoolMonitoredStats.initial_runs _ _ _ _ _ _ _ _ _ Run)),Size.
 cbn[M.initial M.timed T.initial T.locals];apply repeat_length.
Qed.
End SourcePoolMonitoredSize.
Print Assumptions SourcePoolMonitoredSize.workers.
