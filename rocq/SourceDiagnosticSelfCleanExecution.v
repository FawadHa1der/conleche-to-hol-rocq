(** Finite configured checking includes error cleanup of the actual final promise state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIOEffects SourceDriverDiagnostic SourceDiagnosticComplete
 SourceDiagnosticSelfCleanChecks SourceDiagnosticSelfConfiguredExecution.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticSelfCleanExecution.
Module C:=SourceDiagnosticSelfCleanChecks.
Theorem complete mode pins ds hash jobs stride t0:exists choices trace report,
 Runs(C.run mode pins ds hash jobs stride t0 choices)trace
 (Normal(Some(report,SourceDriverDiagnostic.fromCheck(SourceDiagnosticComplete.declarations mode pins ds)))).
Proof.
 destruct(SourceDiagnosticSelfConfiguredExecution.complete mode pins ds hash jobs stride t0)as[choices[trace[report Run]]].
 exists choices,trace,report;rewrite C.exact;exact Run.
Qed.
Theorem accepts_iff mode pins ds hash jobs stride t0 env:
 (SourceDiagnosticComplete.declarations mode pins ds=inr env<->
 exists choices trace report,Runs(C.run mode pins ds hash jobs stride t0 choices)trace(Normal(Some(report,inr env)))).
Proof.
 split.
 - intro Checked;destruct(complete mode pins ds hash jobs stride t0)as[choices[trace[report Run]]].
   rewrite Checked in Run;exists choices,trace,report;exact Run.
 - intros[choices[trace[report Run]]];exact(C.accepted mode pins ds hash jobs stride t0 choices trace report env Run).
Qed.
End SourceDiagnosticSelfCleanExecution.
Print Assumptions SourceDiagnosticSelfCleanExecution.complete.
Print Assumptions SourceDiagnosticSelfCleanExecution.accepts_iff.
