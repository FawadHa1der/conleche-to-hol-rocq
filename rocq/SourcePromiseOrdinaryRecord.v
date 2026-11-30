(** Connect actual ordinary worker/goodB evaluation to the shared record
    publication discipline. The packet argument is the result actually
    computed before publication; equality to the common later view is
    derived from those executions. No canonical-prefix premise remains
    on this branch. The later promise history is ordinary execution
    evidence, not an assumed packet-correctness predicate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseOrdinaryPacket SourcePromiseOrdinaryWorker SourcePromiseValueQueries
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseSlots SourceDeferredPromiseLookup SourceDiagnosticPromiseView SourceDiagnosticWorkerResult
 SourceDiagnosticResult SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters
 SourceInstallComputedControl SourceInstallPublicationControl SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourcePromiseOrdinaryRecord.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem invoked key d states events result computed owner published good checked final cell out:
 0<parts->nth_error ds key=Some d->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)(option(SourceDiagnosticResult.Result SourcePromiseValueQueries.Output))
 (SourcePromiseValueQueries.valueStep d)states events(Some result)computed->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes(SourcePromiseOrdinaryWorker.expanded result))computed=Some published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key(SourcePromiseOrdinaryWorker.expanded result))published good checked->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final->
 SourceInstallPublicationControl.publish SourceDiagnosticInstallPacket.Packet owner
 (SourceDiagnosticInstallPacket.make key(SourcePromiseOrdinaryWorker.expanded result)good)cell=Some out->
 SourceInstallComputedControl.Step SourceDiagnosticInstallPacket.Packet
 (SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key)
 cell SourceTypedRefProtocol.Silent out.
Proof.
 intros Parts At Good Worker Published Checked Later Invoked.
 destruct(SourcePromiseOrdinaryPacket.complete mode fuel pins ds hash parts key d states events result computed owner
 published good checked final Parts At Good Worker Published Checked Later)as[Promise Exact].
 rewrite Exact in Invoked;eapply SourceInstallComputedControl.publish;exact Invoked.
Qed.
End Program.
End SourcePromiseOrdinaryRecord.
Print Assumptions SourcePromiseOrdinaryRecord.invoked.
