(** Complete immediate axiom checking, publication and goodB reads
    determine the installed packet in a common later actual promise view.
    The recursive checker relation is constructed, not supplied. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseAxiomPacket SourcePromiseAxiomWorker CachedState
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseSlots SourceDeferredPromiseLookup SourceDiagnosticPromiseView SourceDiagnosticWorkerResult
 SourceDiagnosticResult SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters
 SourceInstallComputedControl SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseAxiomRecord.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem invoked key cv states events result computed owner published good checked final cell out:
 0<parts->nth_error ds key=Some(DeclAxiom cv)->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseAxiomWorker.Result
 (SourcePromiseAxiomWorker.program mode fuel cv CachedState.empty)states events result computed->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes(SourcePromiseAxiomWorker.expanded result))computed=Some published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key(SourcePromiseAxiomWorker.expanded result))published good checked->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final->
 SourceInstallPublicationControl.publish SourceDiagnosticInstallPacket.Packet owner
 (SourceDiagnosticInstallPacket.make key(SourcePromiseAxiomWorker.expanded result)good)cell=Some out->
 SourceInstallComputedControl.Step SourceDiagnosticInstallPacket.Packet
 (SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key)
 cell SourceTypedRefProtocol.Silent out.
Proof.
 intros Parts At Good Worker Published Checked Later Invoked.
 destruct(SourcePromiseAxiomPacket.complete mode fuel pins ds hash parts key cv states events result computed owner
 published good checked final Parts At Good Worker Published Checked Later)as[Promise Exact].
 rewrite Exact in Invoked;eapply SourceInstallComputedControl.publish;exact Invoked.
Qed.
End Program.
End SourcePromiseAxiomRecord.
Print Assumptions SourcePromiseAxiomRecord.invoked.
