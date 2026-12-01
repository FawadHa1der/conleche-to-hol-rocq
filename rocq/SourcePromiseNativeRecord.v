(** Complete native definition and compiler-trust opaque checking,
    actual publication and goodB reads determine their shared packet
    in one common later actual promise view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseNativePacket SourcePromiseNativeWorker CachedState SourcePromiseNativeInstall
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseSlots SourceDeferredPromiseLookup SourceDiagnosticPromiseView SourceDiagnosticWorkerResult
 SourceDiagnosticResult SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters
 SourceInstallComputedControl SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseNativeRecord.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem invoked key d p states events result computed owner published good checked final cell out:
 0<parts->nth_error ds key=Some d->SourcePromiseNativeInstall.program mode fuel pins d=Some p->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseNativeWorker.Result
 (p CachedState.empty)states events result computed->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes(SourcePromiseNativeWorker.expanded result))computed=Some published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key(SourcePromiseNativeWorker.expanded result))published good checked->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final->
 SourceInstallPublicationControl.publish SourceDiagnosticInstallPacket.Packet owner
 (SourceDiagnosticInstallPacket.make key(SourcePromiseNativeWorker.expanded result)good)cell=Some out->
 SourceInstallComputedControl.Step SourceDiagnosticInstallPacket.Packet
 (SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key)
 cell SourceTypedRefProtocol.Silent out.
Proof.
 intros Parts At Selected Good Worker Published Checked Later Invoked.
 destruct(SourcePromiseNativePacket.complete mode fuel pins ds hash parts key d p states events result computed owner
 published good checked final Parts At Selected Good Worker Published Checked Later)as[Promise Exact].
 rewrite Exact in Invoked;eapply SourceInstallComputedControl.publish;exact Invoked.
Qed.
End Program.
End SourcePromiseNativeRecord.
Print Assumptions SourcePromiseNativeRecord.invoked.
