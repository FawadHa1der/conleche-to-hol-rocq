(** The common execution's actual packet receipts suffice for ordered
    commit. No separate selected scheduler execution or packet computation
    equality is an input. Literal commit control and IO placement remain. *)
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelCallerHistory SourceParallelCallerReceipt
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourceDiagnosticPromiseView SourcePredictionLookup
 SourcePublishedCommit SourceConstructedParallel.
Unset Implicit Arguments.
Module SourceParallelCallerCommit.
Theorem exact T mode fuel pins ds hash parts base gate jobs stride programs visits after packets:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 SourceParallelCallerReceipt.Delivered T mode fuel pins ds hash parts base gate jobs visits packets->
 SourceDiagnosticPacketCommit.run mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot(SourceParallelCallerHistory.promises T after))(SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds).
Proof.
 intros Parts Run Delivery;apply SourceDiagnosticPacketCommit.exact.
 exact(SourceParallelCallerReceipt.packets_exact T mode fuel pins ds hash parts base gate jobs stride programs visits after packets Parts Run Delivery).
Qed.
End SourceParallelCallerCommit.
