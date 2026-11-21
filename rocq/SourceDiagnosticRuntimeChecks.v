(** Promise/reference installation connects to the actual typed monitored
    checker. The value-control install run is constructed, not supplied as
    a worker or result oracle. Full scheduling/native ownership remain open. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreKnot CachedInstallDriver SourceIOEffects SourceDriverDiagnostic
 SourceDiagnosticFailure SourceDiagnosticParallelCommit SourceDiagnosticRuntimeInstall SourceDiagnosticConstructedInstall
 SourceDiagnosticConstructedChecks SourceDiagnosticComplete SourcePoolMonitoredResults.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticRuntimeChecks.
Module I:=SourceDiagnosticRuntimeInstall.
Module P:=SourceDiagnosticParallelCommit.
Module A:=CachedInstallDriver.
Module F:=SourceDiagnosticFailure.
Module M:=SourcePoolMonitoredResults.
Module C:=SourceDiagnosticConstructedChecks.
Local Opaque CoreKnot.checkFuel.
Definition run mode pins ds hash parts owner jobs stride t0 choices:=
 match I.run mode CoreKnot.checkFuel pins ds hash parts owner with
 |None=>Return None
 |Some(P.Verdict(inl error))=>Return(Some(None,inl(F.source error,F.position error)))
 |Some(P.Verdict(inr installed))=>bind(M.check mode(A.environment installed)(A.pendingChecks installed)jobs stride t0 choices)
   (fun result=>Return(C.collected installed result))
 |Some(P.Mispredicted k i reason)=>Return(Some(None,inl(P.mismatch k i reason)))end.
Theorem exact mode pins ds hash parts owner jobs stride t0 choices:0<parts->
 run mode pins ds hash parts owner jobs stride t0 choices=C.run mode pins ds hash parts jobs stride t0 choices.
Proof.
 intro Parts;unfold run;rewrite(I.exact mode CoreKnot.checkFuel pins ds hash parts owner Parts);reflexivity.
Qed.
Theorem accepted mode pins ds hash parts owner jobs stride t0 choices trace report env:0<parts->
 Runs(run mode pins ds hash parts owner jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 SourceDiagnosticComplete.declarations mode pins ds=inr env.
Proof.
 intros Parts Run;rewrite(exact mode pins ds hash parts owner jobs stride t0 choices Parts)in Run.
 exact(C.accepted mode pins ds hash parts jobs stride t0 choices trace report env Parts Run).
Qed.
End SourceDiagnosticRuntimeChecks.
Print Assumptions SourceDiagnosticRuntimeChecks.accepted.
