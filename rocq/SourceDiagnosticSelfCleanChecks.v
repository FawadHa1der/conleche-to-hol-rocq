(** Configured commit executes the source error-cleanup walk before its
    result reaches monitored checking. Cleanup preserves the exact first
    diagnostic and successful environment, including early failures. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreKnot CachedInstallDriver SourceIOEffects SourceDiagnosticFailure
 SourceDiagnosticParallelCommit SourcePoolMonitoredResults SourceDiagnosticConstructedChecks SourceDiagnosticComplete
 SourceDiagnosticCommitCleanup SourceDiagnosticSelfCommitState SourceDiagnosticSelfCommit
 SourceDiagnosticSelfConfigured SourceInstallChunkInitialization.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticSelfCleanChecks.
Module C:=SourceDiagnosticCommitCleanup.
Module S:=SourceDiagnosticSelfCommitState.
Module O:=SourceDiagnosticParallelCommit.
Module F:=SourceDiagnosticFailure.
Module A:=CachedInstallDriver.
Module J:=SourceInstallChunkInitialization.
Module B:=SourceDiagnosticSelfConfigured.
Local Opaque CoreKnot.checkFuel.
Definition run mode pins ds hash jobs stride t0 choices:=
 match S.project(C.run mode CoreKnot.checkFuel pins ds hash(J.parts jobs)(B.owner jobs stride))with
 |None=>Return None
 |Some(O.Verdict(inl error))=>Return(Some(None,inl(F.source error,F.position error)))
 |Some(O.Verdict(inr installed))=>bind(SourcePoolMonitoredResults.check mode(A.environment installed)(A.pendingChecks installed)jobs stride t0 choices)
  (fun result=>Return(SourceDiagnosticConstructedChecks.collected installed result))
 |Some(O.Mispredicted k i reason)=>Return(Some(None,inl(O.mismatch k i reason)))end.
Theorem exact mode pins ds hash jobs stride t0 choices:run mode pins ds hash jobs stride t0 choices=
 B.run mode pins ds hash jobs stride t0 choices.
Proof.
 unfold run,B.run;rewrite B.install_exact,
 (C.exact mode CoreKnot.checkFuel pins ds hash(J.parts jobs)(B.owner jobs stride)(J.parts_positive jobs)),
 (SourceDiagnosticSelfCommit.serial mode CoreKnot.checkFuel pins ds hash(J.parts jobs)(B.owner jobs stride)(J.parts_positive jobs));reflexivity.
Qed.
Theorem accepted mode pins ds hash jobs stride t0 choices trace report env:
 Runs(run mode pins ds hash jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 SourceDiagnosticComplete.declarations mode pins ds=inr env.
Proof.
 intro Run;rewrite exact in Run;exact(B.accepted mode pins ds hash jobs stride t0 choices trace report env Run).
Qed.
End SourceDiagnosticSelfCleanChecks.
Print Assumptions SourceDiagnosticSelfCleanChecks.accepted.
