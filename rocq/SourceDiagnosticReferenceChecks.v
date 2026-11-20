(** A computed complete reference schedule for the actual rich checker. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDiagnosticPoolReferences SourceDiagnosticPoolReferenceDrive
 SourceDiagnosticPoolReferenceMacroRuns SourceDiagnosticPoolReferenceCollected CachedScheduledChecks
 SourceDiagnosticExecutable SourceDiagnosticCheckFold.
Unset Implicit Arguments.
Module SourceDiagnosticReferenceChecks.
Module P:=SourceDiagnosticPoolReferences.
Definition state mode fe pcs jobs:=SourceDiagnosticPoolReferenceDrive.execute
 (SourceDiagnosticExecutable.core mode)fe pcs(CachedScheduledChecks.count jobs(length pcs)).
Definition check mode fe pcs jobs:=SourceDiagnosticPoolReferenceCollected.collect pcs(state mode fe pcs jobs).
Theorem execution mode fe pcs jobs:
 P.Runs(SourceDiagnosticExecutable.core mode)fe pcs
 (P.initial(CachedScheduledChecks.count jobs(length pcs))(length pcs))(state mode fe pcs jobs) /\
 P.finished(state mode fe pcs jobs)=true.
Proof.
 exact(SourceDiagnosticPoolReferenceMacroRuns.complete mode(SourceDiagnosticExecutable.core mode)fe pcs
   (CachedScheduledChecks.count jobs(length pcs))(SourceDiagnosticExecutable.core_related mode)).
Qed.
Theorem exact mode fe pcs jobs:check mode fe pcs jobs=
 SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs.
Proof.
 destruct(execution mode fe pcs jobs)as[Trace Finished].
 exact(SourceDiagnosticPoolReferenceCollected.exact mode(SourceDiagnosticExecutable.core mode)fe pcs
   (CachedScheduledChecks.count jobs(length pcs))(state mode fe pcs jobs)
   (SourceDiagnosticExecutable.core_related mode)(CachedScheduledChecks.positive jobs(length pcs))Trace Finished).
Qed.
End SourceDiagnosticReferenceChecks.
Print Assumptions SourceDiagnosticReferenceChecks.execution.
Print Assumptions SourceDiagnosticReferenceChecks.exact.
