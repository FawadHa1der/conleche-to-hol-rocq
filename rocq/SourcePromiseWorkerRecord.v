(** Complete worker checking, actual promise publication
    and goodB reads determine the shared packet in one common later
    actual promise view, including generated projection tables. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerPacket SourcePromiseWorker CachedState SourcePromiseWorkerProgram
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseSlots SourceDeferredPromiseLookup SourceDiagnosticPromiseView SourceDiagnosticWorkerResult
 SourceDiagnosticResult SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters
 SourceInstallComputedControl SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseWorkerRecord.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem invoked key d states events result computed owner published good checked final cell out:
 0<parts->nth_error ds key=Some d->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
 (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes result)computed=Some published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key result)published good checked->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final->
 SourceInstallPublicationControl.publish SourceDiagnosticInstallPacket.Packet owner
 (SourceDiagnosticInstallPacket.make key result good)cell=Some out->
 SourceInstallComputedControl.Step SourceDiagnosticInstallPacket.Packet
 (SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key)
 cell SourceTypedRefProtocol.Silent out.
Proof.
 intros Parts At Good Worker Published Checked Later Invoked.
 destruct(SourcePromiseWorkerPacket.complete mode fuel pins ds hash parts key d states events result computed owner
 published good checked final Parts At Good Worker Published Checked Later)as[Promise Exact].
 rewrite Exact in Invoked;eapply SourceInstallComputedControl.publish;exact Invoked.
Qed.
End Program.
End SourcePromiseWorkerRecord.
