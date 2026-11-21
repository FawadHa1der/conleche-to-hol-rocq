(** Full rich worker results depend only on strictly earlier published
    slots. The proof uses equality of the actual finite worker views;
    no error-message equality is inferred from error erasure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePredictionLookup SourcePredictionCounters
 SourcePublishedCommit SourceWorkerSlotPrefix SourceDiagnosticWorkerResult.
Unset Implicit Arguments.
Module SourceDiagnosticWorkerPrefix.
Theorem worker mode fuel pins ds hash parts k slots other:0<parts->k<length ds->
 SourceWorkerSlotPrefix.EqualBefore k slots other->
 SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)slots
 (SourcePublishedCommit.counters ds hash parts)k=
 SourceDiagnosticWorkerResult.workerRes mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)other
 (SourcePublishedCommit.counters ds hash parts)k.
Proof.
 intros Parts Inside Equal;unfold SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite(SourcePredictionCounters.counter_at ds hash parts k Parts Inside).
 destruct(nth_error ds k);[rewrite(SourceWorkerSlotPrefix.view ds hash parts k slots other Parts Equal)|];reflexivity.
Qed.
End SourceDiagnosticWorkerPrefix.
Print Assumptions SourceDiagnosticWorkerPrefix.worker.
