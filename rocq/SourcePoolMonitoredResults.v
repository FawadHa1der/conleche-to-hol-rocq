(** The typed monitored-pool IO execution reaches the same rich checker
    result, with source worker-error precedence. These theorems use the
    actual executable core, concrete pool steps and observed IO replies. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolMonitoredIO SourcePoolMonitoredCollected
 SourcePoolMonitoredCounter SourcePoolWaitResults SourcePoolWaitIO SourceDiagnosticExecutable
 SourceDiagnosticCheckFold SourceDriverDiagnostic CachedScheduledChecks SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredResults.
Module M:=SourcePoolMonitoredTasks.
Module I:=SourcePoolMonitoredIO.
Module D:=SourceDriverDiagnostic.
Definition check mode fe pcs jobs stride t0 choices:=
 bind(I.execute(SourceDiagnosticExecutable.core mode)fe pcs stride t0 choices
   (M.initial stride(CachedScheduledChecks.count jobs(length pcs))(length pcs)))
 (fun result=>Return(match result with None=>None|Some out=>M.finish pcs out end)).
Theorem completed mode fe pcs jobs stride t0 choices trace rep result:
 Runs(check mode fe pcs jobs stride t0 choices)trace(Normal(Some(rep,result)))->
 exists out,M.Runs(SourceDiagnosticExecutable.core mode)fe pcs stride t0
   (M.initial stride(CachedScheduledChecks.count jobs(length pcs))(length pcs))trace out /\
 M.finish pcs out=Some(rep,result) /\ SourcePoolProgressCounter.SourcePoolProgressCounter.Good(M.counter out).
Proof.
 intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)
 as[returned[before[after[Events[Body Last]]]]].
 destruct returned as[out|];[|inversion Last].
 assert(Finished:M.finish pcs out=Some(rep,result))by(inversion Last;reflexivity).
 assert(Empty:after=[])by(inversion Last;reflexivity);subst after;rewrite app_nil_r in Events;subst trace.
 pose proof(I.observed _ _ _ _ _ _ _ _ _ Body)as Trace;exists out;split;[exact Trace|split;[exact Finished|]].
 exact(proj1(SourcePoolMonitoredCounter.initial_runs _ _ _ _ _ _ _ _ _ Trace)).
Qed.
Theorem accepted mode fe pcs jobs stride t0 choices trace rep:
 Runs(check mode fe pcs jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs=inr tt.
Proof.
 intro Run;destruct(completed _ _ _ _ _ _ _ _ _ _ Run)as[out[Trace[Finish _]]].
 exact(SourcePoolMonitoredCollected.accepted mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
 stride t0 trace out rep(CachedScheduledChecks.positive jobs(length pcs))Trace Finish).
Qed.
Theorem healthy mode fe pcs jobs stride t0 choices trace rep result:
 Runs(check mode fe pcs jobs stride t0 choices)trace(Normal(Some(rep,result)))->
 (forall out,M.Runs(SourceDiagnosticExecutable.core mode)fe pcs stride t0
   (M.initial stride(CachedScheduledChecks.count jobs(length pcs))(length pcs))trace out->
   M.finish pcs out=Some(rep,result)->SourcePoolWaitResults.failure(M.waited out)=None)->
 result=D.fromCheck(SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs).
Proof.
 intros Run Healthy;destruct(completed _ _ _ _ _ _ _ _ _ _ Run)as[out[Trace[Finish _]]].
 exact(SourcePoolMonitoredCollected.normal mode fe pcs(CachedScheduledChecks.count jobs(length pcs))
 stride t0 trace out rep result(CachedScheduledChecks.positive jobs(length pcs))Trace Finish(Healthy out Trace Finish)).
Qed.
End SourcePoolMonitoredResults.
Print Assumptions SourcePoolMonitoredResults.accepted.
