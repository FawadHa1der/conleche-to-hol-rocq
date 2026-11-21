(** Fully computed logical parallel installation with exact rich errors.
    All slot contents, predictions, visibility counters and delivered record
    indices are computed. Native publication/scheduler refinement is separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedInstallDriver SourcePredictionLookup SourcePublishedCommit
 SourceConstructedSlots SourceConstructedParallel SourceDiagnosticResult SourceDiagnosticWorkerResult
 SourceDiagnosticConstructedInstall SourceDiagnosticParallelCommit SourceDiagnosticParallelExact SourceDiagnosticInstallFold SourceDiagnosticComplete.
Unset Implicit Arguments.
Module SourceDiagnosticConstructedParallel.
Include SourceDiagnosticConstructedInstall.
Theorem publication mode fuel pins ds hash parts:0<parts->forall k,k<List.length ds->
 List.nth_error(slots mode fuel pins ds hash parts)k=
 Some(W.slotOfRes(W.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (slots mode fuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts)k)).
Proof.
 intros Parts k Inside;rewrite W.slot_erase,W.erase;apply SourceConstructedSlots.complete;assumption.
Qed.
Theorem exact mode fuel pins ds hash parts:0<parts->
 run mode fuel pins ds hash parts=P.Verdict
 (SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial).
Proof.
 intro Parts;pose proof(SourceConstructedParallel.exact mode fuel pins(R.tag W.missing)ds hash parts Parts)as Prior.
 unfold SourceConstructedParallel.run in Prior;rewrite <-P.run_erase in Prior.
 unfold run,slots;destruct(P.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceConstructedSlots.all mode fuel pins(R.tag W.missing)ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds))as[result|k i reason]eqn:Run;
 [|discriminate].
 f_equal;symmetry;exact(SourceDiagnosticParallelExact.actual mode fuel pins ds hash parts
 (SourceConstructedSlots.all mode fuel pins(R.tag W.missing)ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds)result Run).
Qed.
End SourceDiagnosticConstructedParallel.
Print Assumptions SourceDiagnosticConstructedParallel.publication.
Print Assumptions SourceDiagnosticConstructedParallel.exact.
