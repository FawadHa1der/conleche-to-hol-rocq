(** The literal computation prefix of installAndPublish: execute the
    whole worker, resolve its promise, then perform the goodB reads.
    Progress and packet coherence follow from those actual operations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseWorkerProgram SourcePromiseWorkerPacket
 SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries SourcePromiseArrayHistory
 SourcePromiseSlots SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourceDiagnosticPromiseView
 SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket SourcePredictionLookup SourcePublishedCommit SourceSkelCounters.
Unset Implicit Arguments.
Module SourcePromiseWorkerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Inductive Run states owner key checked packet:Prop:=
 |run:forall d events result computed published good,
 nth_error ds key=Some d->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
 (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes result)computed=Some published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key result)published good checked->
 packet=SourceDiagnosticInstallPacket.make key result good->Run states owner key checked packet.
Theorem progress states owner key checked packet:Run states owner key checked packet->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states checked.
Proof.
 intro Executed;destruct Executed as[d events result computed published good At Good Worker Published Checked PacketEq].
 eapply SourcePromiseWorkerPacket.append.
 - apply(SourceDeferredPromiseTrace.progress hash(SourcePredictionLookup.actual ds hash parts)states events computed).
   exact(SourcePromiseQueryProgram.trace hash(SourcePredictionLookup.actual ds hash parts)
   (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseWorkerProgram.Result
   (SourcePromiseWorkerProgram.program mode fuel pins d)states events result computed Worker).
 - eapply SourcePromiseWorkerPacket.append.
   + eapply SourcePromiseArrayHistory.publish;exact Published.
   + eapply SourcePromiseSlotProgram.history;exact Checked.
Qed.
Theorem good states owner key checked packet:Run states owner key checked packet->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot checked.
Proof.
 intro Executed;pose proof(progress states owner key checked packet Executed)as Trace.
 destruct Executed;exact(proj1(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot states checked Trace H0)).
Qed.
Theorem stable states owner key checked packet final:0<parts->Run states owner key checked packet->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final->
 packet=SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts Executed Later;destruct Executed as[d events result computed published good At Good Worker Published Checked PacketEq].
 subst packet;exact(proj2(SourcePromiseWorkerPacket.complete mode fuel pins ds hash parts key d states events result
 computed owner published good checked final Parts At Good Worker Published Checked Later)).
Qed.
End Program.
End SourcePromiseWorkerExecution.
