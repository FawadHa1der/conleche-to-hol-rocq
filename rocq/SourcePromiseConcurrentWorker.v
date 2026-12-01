(** Whole worker checking, a real resolver call with overlapping pending
    callers, and goodB reads. Packet coherence depends on executed queries
    and monotone promise history, not on a globally idle resolver state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerProgram SourcePromiseWorker SourcePromiseWorkerPacket
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseResolverArray SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourceDiagnosticPromiseView
 SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket
 SourcePredictionLookup SourcePublishedCommit SourceSkelCounters.
Unset Implicit Arguments.
Module SourcePromiseConcurrentWorker.
Module H:=SourcePromiseArrayHistory.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Inductive Run states owner key checked packet:Prop:=
 |run:forall d events result computed published good,
 nth_error ds key=Some d->H.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
 (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed->
 SourcePromiseResolverArray.Interleaved SourceDeferredPromiseLookup.Slot owner key
 (Some(SourceDiagnosticWorkerResult.slotOfRes result))computed published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key result)published good checked->
 packet=SourceDiagnosticInstallPacket.make key result good->Run states owner key checked packet.
Theorem progress states owner key checked packet:Run states owner key checked packet->
 H.Runs SourceDeferredPromiseLookup.Slot states checked.
Proof.
 intro Actual;destruct Actual as[d events result computed published good At Good Worker Published Checked Packet].
 eapply SourcePromiseWorkerPacket.append.
 - apply(SourceDeferredPromiseTrace.progress hash(SourcePredictionLookup.actual ds hash parts)states events computed).
   exact(SourcePromiseQueryProgram.trace hash(SourcePredictionLookup.actual ds hash parts)
    (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
    (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed Worker).
 - eapply SourcePromiseWorkerPacket.append.
   + eapply SourcePromiseResolverArray.interleaved_history;exact Published.
   + eapply SourcePromiseSlotProgram.history;exact Checked.
Qed.
Theorem stable states owner key checked packet final:0<parts->Run states owner key checked packet->
 H.Runs SourceDeferredPromiseLookup.Slot checked final->
 packet=SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts Actual Later;destruct Actual as[d events result computed published good At Good Worker Published Checked Packet];subst packet.
 pose proof(SourcePromiseQueryProgram.trace hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
 (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed Worker)as Reads.
 pose proof(proj1(H.history SourceDeferredPromiseLookup.Slot states computed
 (SourceDeferredPromiseTrace.progress hash _ states events computed Reads)Good))as ComputedGood.
 pose proof(SourcePromiseResolverArray.interleaved_history SourceDeferredPromiseLookup.Slot owner key _ computed published Published)as PublishRun.
 pose proof(proj1(H.history SourceDeferredPromiseLookup.Slot computed published PublishRun ComputedGood))as PublishedGood.
 pose proof(SourcePromiseSlotProgram.history bool _ published good checked Checked)as CheckedRun.
 assert(Future:H.Runs SourceDeferredPromiseLookup.Slot computed final).
 { eapply SourcePromiseWorkerPacket.append;[exact PublishRun|eapply SourcePromiseWorkerPacket.append;[exact CheckedRun|exact Later]]. }
 pose proof(SourcePromiseWorker.stable mode fuel pins ds hash parts key d states events result computed final Parts At Good Worker Future)as FinalResult.
 pose proof(SourcePromiseCommitQueries.retained ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key result published good checked final Checked PublishedGood Later)as FinalGood.
 rewrite SourceDiagnosticPromiseReadTrace.snapshot in FinalGood;unfold SourceDiagnosticInstallPacket.computed.
 change(SourceDiagnosticInstallPacket.make key result good=
 SourceDiagnosticInstallPacket.make key(SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts final key)
 (SourceDiagnosticWorkerResult.goodB ds hash(SourcePredictionLookup.actual ds hash parts)(SourceDiagnosticPromiseView.snapshot final)
 (SourcePublishedCommit.counters ds hash parts)key(SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts final key))).
 rewrite FinalResult,FinalGood;reflexivity.
Qed.
End Program.
End SourcePromiseConcurrentWorker.
