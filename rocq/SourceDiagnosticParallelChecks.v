(** Actual rich parallel installation followed by the monitored checker.
    The computed prediction base replaces a supplied injection premise;
    finite slot/delivery observations still require native provenance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import CoreKnot SourceIndex CachedInstallDriver SourcePredictionLookup SourceDiagnosticComplete
 SourceDiagnosticParallelCommit SourceDiagnosticParallelAccepted SourcePoolMonitoredResults SourcePoolMonitoredDeclarations SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticParallelChecks.
Module P:=SourceDiagnosticParallelCommit.
Module D:=CachedInstallDriver.
Local Opaque SourceDiagnosticComplete.step SourcePoolMonitoredResults.check CoreKnot.checkFuel.
Theorem accepted mode pins ds hash parts slots vis replies installed jobs stride t0 choices trace rep:
 P.run mode CoreKnot.checkFuel pins ds hash(SourcePredictionLookup.actual ds hash parts)slots vis replies=P.Verdict(inr installed)->
 Runs(SourcePoolMonitoredResults.check mode(D.environment installed)(D.pendingChecks installed)jobs stride t0 choices)
   trace(Normal(Some(rep,inr tt)))->
 SourceDiagnosticComplete.declarations mode pins ds=inr(SourceIndex.environment(D.environment installed)).
Proof.
 intros Installed Checked;exact(SourcePoolMonitoredDeclarations.accepted mode pins ds installed jobs stride t0 choices trace rep
   (SourceDiagnosticParallelAccepted.actual _ _ _ _ _ _ _ _ _ _ Installed)Checked).
Qed.
End SourceDiagnosticParallelChecks.
Print Assumptions SourceDiagnosticParallelChecks.accepted.
