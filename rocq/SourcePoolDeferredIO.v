(** Observed typed pool IO preserves source-positioned full statistics,
    ordered task replies, the fixed worker count and the final verdict. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolMonitoredResults SourcePoolDeferredStats SourcePoolDeferredReport
 SourcePoolStatsDelay SourcePoolWaitResults SourcePoolWaitIO SourceDiagnosticExecutable CachedScheduledChecks SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolDeferredIO.
Module M:=SourcePoolMonitoredTasks.
Module L:=SourcePoolDeferredStats.
Module R:=SourcePoolDeferredReport.
Module W:=SourcePoolWaitResults.
Theorem completed mode fe pcs jobs stride t0 choices trace rep result:
 Runs(SourcePoolMonitoredResults.check mode fe pcs jobs stride t0 choices)trace(Normal(Some(rep,result)))->
 exists out final values started ended,
 R.Recorded(SourceDiagnosticExecutable.core mode)fe pcs stride t0
 (M.initial stride(CachedScheduledChecks.count jobs(length pcs))(length pcs))
 (repeat SourcePoolStatsDelay.initial(CachedScheduledChecks.count jobs(length pcs)))trace values out final /\
 L.Aligned out final /\
 rep=SourcePoolWaitIO.report(CachedScheduledChecks.count jobs(length pcs))started ended(W.gather values W.initial) /\
 result=SourcePoolWaitIO.verdict pcs(W.gather values W.initial).
Proof.
 intro Run;destruct(SourcePoolMonitoredResults.completed _ _ _ _ _ _ _ _ _ _ Run)as[out[Trace[Finish _]]].
 destruct(R.completed _ _ _ _ _ _ _ _ _ _ _ Trace Finish)as[final[values[started[ended[History[Good[Phase[Report Result]]]]]]]].
 exists out,final,values,started,ended;split;[exact History|split;[exact Good|split;assumption]].
Qed.
End SourcePoolDeferredIO.
Print Assumptions SourcePoolDeferredIO.completed.
