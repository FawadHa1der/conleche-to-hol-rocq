(** The concrete logical slot array and parallel commit inputs. Proofs
    of exact outcomes are kept separate from this executable definition. *)
From ConLeche Require Import Syntax SourcePredictionLookup SourcePublishedCommit
 SourceConstructedSlots SourceConstructedParallel SourceDiagnosticResult SourceDiagnosticWorkerResult
 SourceDiagnosticParallelCommit.
Unset Implicit Arguments.
Module SourceDiagnosticConstructedInstall.
Module P:=SourceDiagnosticParallelCommit.
Module W:=SourceDiagnosticWorkerResult.
Module R:=SourceDiagnosticResult.
Definition slots mode fuel pins ds hash parts:=
 SourceConstructedSlots.all mode fuel pins(R.tag W.missing)ds hash parts.
Definition run mode fuel pins ds hash parts:=P.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (slots mode fuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds).
End SourceDiagnosticConstructedInstall.
