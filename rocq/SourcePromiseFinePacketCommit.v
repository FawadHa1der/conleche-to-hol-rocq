(** Commit consumes the packets delivered by actual record reads or
    completed self-installs. The worker-index presentation is derived
    from those receipts in one common later actual promise state. *)
From ConLeche Require Import Syntax SourcePromiseFinePacketReceipt SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit
 SourceDiagnosticPromiseView SourcePredictionLookup SourcePublishedCommit SourceConstructedParallel.
Unset Implicit Arguments.
Module SourcePromiseFinePacketCommit.
Theorem exact mode fuel pins ds hash parts base gate jobs final packets:0<parts->
 SourcePromiseFinePacketReceipt.Delivered mode fuel pins ds hash parts base gate jobs final packets->
 SourceDiagnosticPacketCommit.run mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds).
Proof.
 intros Parts Receipts;apply SourceDiagnosticPacketCommit.exact.
 exact(SourcePromiseFinePacketReceipt.packets_exact mode fuel pins ds hash parts base gate jobs final packets Parts Receipts).
Qed.
End SourcePromiseFinePacketCommit.
