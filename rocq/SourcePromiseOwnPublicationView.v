(** Publishing one's own promise leaves every earlier logical slot
    unchanged, even when some of those promises remain unresolved.
    Hence the source worker result is unchanged by its own publication,
    and the packet's computed field uses the resulting logical view.
    This needs no canonical-prefix or fresh-promise premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePromiseSlots SourcePromisePublicationFrame
 SourceDiagnosticPromiseView SourceWorkerSlotPrefix SourceDiagnosticWorkerPrefix SourceDiagnosticWorkerResult
 SourceDiagnosticInstallPublication SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit.
Unset Implicit Arguments.
Module SourcePromiseOwnPublicationView.
Theorem prefix owner key value states next:
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key value states=Some next->
 SourceWorkerSlotPrefix.EqualBefore key(SourceDiagnosticPromiseView.snapshot states)(SourceDiagnosticPromiseView.snapshot next).
Proof.
 intros Published other Earlier;unfold SourceDiagnosticPromiseView.snapshot;rewrite !nth_error_map.
 rewrite(SourcePromisePublicationFrame.others SourceDiagnosticPromiseView.Slot owner key value states next Published other ltac:(lia));reflexivity.
Qed.
Theorem worker mode fuel pins ds hash parts states next owner key value:0<parts->key<length ds->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key value states=Some next->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts states key=
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts next key.
Proof.
 intros Parts Inside Published;unfold SourceDiagnosticPromiseView.worker.
 apply SourceDiagnosticWorkerPrefix.worker;[exact Parts|exact Inside|eapply prefix;exact Published].
Qed.
Theorem packet mode fuel pins ds hash parts states next owner key:0<parts->key<length ds->
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts states owner key=Some next->
 SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts states next key=
 SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot next)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts Inside Published;unfold SourceDiagnosticInstallPublication.packet.
 rewrite(worker mode fuel pins ds hash parts states next owner key _ Parts Inside Published);reflexivity.
Qed.
End SourcePromiseOwnPublicationView.
Print Assumptions SourcePromiseOwnPublicationView.worker.
Print Assumptions SourcePromiseOwnPublicationView.packet.
