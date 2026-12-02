(** Connect actual retained-install receipts in the dynamic runtime to
    the existing ordered packet-consuming checker. Delivery is still an
    enclosing task-control obligation; no packet computation equality or
    independently chosen scheduler history is an input. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelCallerHistory
 SourceParallelRetainedReceipt SourceParallelInstallBody SourcePromiseFineHistory
 SourceDiagnosticPacketCommit SourceDiagnosticParallelCommit SourceDiagnosticPromiseView SourcePredictionLookup
 SourcePublishedCommit SourceConstructedParallel.
Unset Implicit Arguments.
Module SourceParallelRetainedCommit.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Delivered visits(packets:list(option SourceParallelInstallBody.Packet)):=forall key,key<length ds->
 exists packet,nth_error packets key=Some(Some packet) /\ SourceParallelRetainedReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet.
Theorem packets_exact stride programs visits after packets:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 Delivered visits packets->forall key,key<length ds->
 nth_error packets key=Some(Some(SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelCallerHistory.promises T after)key)).
Proof.
 intros Parts Run Delivery key Inside;destruct(Delivery key Inside)as[packet[At Receipt]].
 rewrite(SourceParallelRetainedReceipt.exact T mode fuel pins ds hash parts base gate jobs stride programs visits after key packet Parts Run Receipt)in At;exact At.
Qed.
Theorem exact stride programs visits after packets:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->
 Delivered visits packets->
 SourceDiagnosticPacketCommit.run mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)packets=
 SourceDiagnosticParallelCommit.run mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot(SourceParallelCallerHistory.promises T after))(SourcePublishedCommit.counters ds hash parts)(SourceConstructedParallel.replies ds).
Proof.
 intros Parts Run Delivery;apply SourceDiagnosticPacketCommit.exact.
 exact(packets_exact stride programs visits after packets Parts Run Delivery).
Qed.
End Program.
End SourceParallelRetainedCommit.
Print Assumptions SourceParallelRetainedCommit.exact.
