(** Finite execution existence is proved separately from acceptance,
    avoiding loading the entire execution construction at every semantic endpoint. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreKnot SourceIndex CachedInstallDriver SourceStats SourceIOEffects
 SourceDriverDiagnostic SourceDiagnosticFailure SourceDiagnosticComplete SourceDiagnosticDriver SourceDiagnosticCheckFold
 SourceDiagnosticExecutable SourceDiagnosticInstallFold SourceDiagnosticParallelCommit SourceDiagnosticConstructedParallel
 SourceDiagnosticConstructedChecks SourcePoolMonitoredResults SourcePoolMonitoredIOExecution.
Import ListNotations SourceIOEffects SourceDiagnosticConstructedChecks.
Unset Implicit Arguments.
Module SourceDiagnosticConstructedExecution.
Local Opaque SourceDiagnosticComplete.step SourceDiagnosticExecutable.core CoreKnot.checkFuel.
Theorem complete mode pins ds hash parts jobs stride t0:0<parts->
 exists choices trace report,Runs(run mode pins ds hash parts jobs stride t0 choices)trace
 (Normal(Some(report,D.fromCheck(SourceDiagnosticComplete.declarations mode pins ds)))).
Proof.
 intro Parts;unfold run;rewrite(SourceDiagnosticConstructedParallel.exact mode CoreKnot.checkFuel pins ds hash parts Parts).
 unfold SourceDiagnosticComplete.declarations,SourceDiagnosticDriver.checkDecls,SourceDiagnosticCheckFold.checkDecls.
 destruct(SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)ds A.initial)as[error|installed]eqn:Installed.
 - exists [],[],None;constructor.
 - destruct(SourcePoolMonitoredIOExecution.complete mode(A.environment installed)(A.pendingChecks installed)jobs stride t0)
   as[choices[trace[rep Run]]].
   exists choices,trace,(Some rep);rewrite <-(app_nil_r trace).
   eapply bind_normal;[exact Run|].
   unfold collected,finish;cbn[option_map fst snd].
   destruct(SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)(A.environment installed)(A.pendingChecks installed));constructor.
Qed.
Theorem accepts_iff mode pins ds hash parts jobs stride t0 env:0<parts->
 (SourceDiagnosticComplete.declarations mode pins ds=inr env<->
 exists choices trace report,Runs(run mode pins ds hash parts jobs stride t0 choices)trace(Normal(Some(report,inr env)))).
Proof.
 intro Parts;split.
 - intro Checked;destruct(complete mode pins ds hash parts jobs stride t0 Parts)as[choices[trace[report Run]]].
   rewrite Checked in Run;exists choices,trace,report;exact Run.
 - intros[choices[trace[report Run]]];exact(accepted mode pins ds hash parts jobs stride t0 choices trace report env Parts Run).
Qed.
End SourceDiagnosticConstructedExecution.
Print Assumptions SourceDiagnosticConstructedExecution.complete.
Print Assumptions SourceDiagnosticConstructedExecution.accepts_iff.
