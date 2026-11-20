(** Complete immediate installation followed by computed parallel phase B.
    This value-level endpoint uses the actual rich checker and concrete
    finite spawn/reference/join schedule. Parallel installation and IO
    telemetry require separate source-driver refinements. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreKnot SourceIndex CachedInstallDriver SourceDiagnosticComplete
 SourceDiagnosticInstallFold SourceDiagnosticCheckFold SourceDiagnosticExecutable SourceDiagnosticDriver
 SourceDiagnosticPoolTaskExecute SourceDiagnosticPoolTasks SourceDiagnosticFullPool SourceDiagnosticFailure.
Unset Implicit Arguments.
Module SourceDiagnosticPooledDeclarations.
Module A:=CachedInstallDriver.
Module F:=SourceDiagnosticFailure.
Module T:=SourceDiagnosticPoolTasks.
Local Opaque CoreKnot.checkFuel SourceDiagnosticComplete.step SourceDiagnosticExecutable.core.
Definition checked(p:A.Accumulator)(result:F.Result unit):=match result with
 |inl error=>inl error|inr _=>inr(SourceIndex.environment(A.environment p))end.
Definition run mode pins ds jobs:option(F.Result Env):=
 match SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)ds A.initial with
 |inl error=>Some(inl error)
 |inr p=>option_map(checked p)
   (SourceDiagnosticPoolTaskExecute.run mode(A.environment p)(A.pendingChecks p)jobs)end.
Theorem exact mode pins ds jobs:run mode pins ds jobs=Some(SourceDiagnosticComplete.declarations mode pins ds).
Proof.
 unfold run,SourceDiagnosticComplete.declarations,SourceDiagnosticDriver.checkDecls,SourceDiagnosticCheckFold.checkDecls.
 destruct(SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)ds A.initial)as[error|p].
 - reflexivity.
 - rewrite SourceDiagnosticPoolTaskExecute.complete;unfold checked;cbn[option_map];reflexivity.
Qed.
Theorem schedule mode pins ds p count out result:
 SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)ds A.initial=inr p->
 0<count->T.Runs(SourceDiagnosticExecutable.core mode)(A.environment p)(A.pendingChecks p)
   (T.initial count(length(A.pendingChecks p)))out->
 T.finish(A.pendingChecks p)out=Some result->
 checked p result=SourceDiagnosticComplete.declarations mode pins ds.
Proof.
 intros Installed Positive Trace Finished.
 pose proof(SourceDiagnosticFullPool.exact mode(A.environment p)(A.pendingChecks p)count out result
   Positive Trace Finished)as Result.
 unfold SourceDiagnosticComplete.declarations,SourceDiagnosticDriver.checkDecls,SourceDiagnosticCheckFold.checkDecls.
 rewrite Installed,Result;reflexivity.
Qed.
End SourceDiagnosticPooledDeclarations.
Print Assumptions SourceDiagnosticPooledDeclarations.exact.
Print Assumptions SourceDiagnosticPooledDeclarations.schedule.
