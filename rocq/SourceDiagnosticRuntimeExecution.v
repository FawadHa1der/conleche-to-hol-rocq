(** Construct the complete finite value-control installer and typed
    monitored checker execution, with exact rich serial diagnostics. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIOEffects SourceDriverDiagnostic SourceDiagnosticComplete
 SourceDiagnosticRuntimeChecks SourceDiagnosticConstructedExecution.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticRuntimeExecution.
Theorem complete mode pins ds hash parts owner jobs stride t0:0<parts->
 exists choices trace report,Runs(SourceDiagnosticRuntimeChecks.run mode pins ds hash parts owner jobs stride t0 choices)trace
 (Normal(Some(report,SourceDriverDiagnostic.fromCheck(SourceDiagnosticComplete.declarations mode pins ds)))).
Proof.
 intro Parts;destruct(SourceDiagnosticConstructedExecution.complete mode pins ds hash parts jobs stride t0 Parts)
 as[choices[trace[report Run]]];exists choices,trace,report.
 rewrite(SourceDiagnosticRuntimeChecks.exact mode pins ds hash parts owner jobs stride t0 choices Parts);exact Run.
Qed.
Theorem accepts_iff mode pins ds hash parts owner jobs stride t0 env:0<parts->
 (SourceDiagnosticComplete.declarations mode pins ds=inr env<->
 exists choices trace report,Runs(SourceDiagnosticRuntimeChecks.run mode pins ds hash parts owner jobs stride t0 choices)trace
  (Normal(Some(report,inr env)))).
Proof.
 intro Parts;split.
 - intro Checked;destruct(complete mode pins ds hash parts owner jobs stride t0 Parts)as[choices[trace[report Run]]].
   rewrite Checked in Run;exists choices,trace,report;exact Run.
 - intros[choices[trace[report Run]]];exact(SourceDiagnosticRuntimeChecks.accepted mode pins ds hash parts owner jobs stride t0 choices trace report env Parts Run).
Qed.
End SourceDiagnosticRuntimeExecution.
Print Assumptions SourceDiagnosticRuntimeExecution.complete.
Print Assumptions SourceDiagnosticRuntimeExecution.accepts_iff.
