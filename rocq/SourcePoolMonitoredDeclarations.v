(** The actual monitored check phase after immediate source installation.
    Parallel installation is a separate obligation. The premise names the
    executed installation result, rather than assuming a semantic model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import CoreKnot SourceIndex CachedInstallDriver SourceDiagnosticComplete SourceDiagnosticInstallFold
 SourceDiagnosticCheckFold SourceDiagnosticExecutable SourceDiagnosticDriver SourcePoolMonitoredResults SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredDeclarations.
Module A:=CachedInstallDriver.
Local Opaque SourceDiagnosticComplete.step SourceDiagnosticExecutable.core CoreKnot.checkFuel.
Theorem accepted mode pins ds installed jobs stride t0 choices trace rep:
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)ds A.initial=inr installed->
 Runs(SourcePoolMonitoredResults.check mode(A.environment installed)(A.pendingChecks installed)
   jobs stride t0 choices)trace(Normal(Some(rep,inr tt)))->
 SourceDiagnosticComplete.declarations mode pins ds=inr(SourceIndex.environment(A.environment installed)).
Proof.
 intros Installed Run;pose proof(SourcePoolMonitoredResults.accepted _ _ _ _ _ _ _ _ _ Run)as Checked.
 unfold SourceDiagnosticComplete.declarations,SourceDiagnosticDriver.checkDecls,SourceDiagnosticCheckFold.checkDecls.
 rewrite Installed,Checked;reflexivity.
Qed.
End SourcePoolMonitoredDeclarations.
Print Assumptions SourcePoolMonitoredDeclarations.accepted.
