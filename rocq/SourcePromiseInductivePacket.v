(** Complete general-inductive checking, actual promise publication
    and goodB reads determine the shared packet in one common later
    actual promise view, including generated projection tables. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseQueryProgram SourcePromiseSlotProgram SourcePromiseCommitQueries
 CachedState SourcePromiseInductiveWorker SourcePromiseInductiveInstall SourcePromiseArrayHistory
 SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace
 SourceDiagnosticWorkerResult SourceDiagnosticInstallPacket SourceDiagnosticResult SourcePredictionLookup
 SourcePublishedCommit SourceSkelCounters SourcePromiseSlots.
Unset Implicit Arguments.
Module SourcePromiseInductivePacket.
Theorem append states mid out:SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states mid->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot states out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourcePromiseArrayHistory.more;[exact H|apply IHRun;exact Tail]]. Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem complete key d p states events result computed owner published good checked final:
 0<parts->nth_error ds key=Some d->SourcePromiseInductiveInstall.program mode fuel pins d=Some p->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseInductiveWorker.Result
 (p CachedState.empty)states events result computed->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key
 (SourceDiagnosticWorkerResult.slotOfRes(SourcePromiseInductiveWorker.expanded result))computed=Some published->
 SourcePromiseSlotProgram.Runs bool(SourcePromiseCommitQueries.goodB ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key(SourcePromiseInductiveWorker.expanded result))published good checked->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot checked final->
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts computed owner key=Some published /\
 SourceDiagnosticInstallPacket.make key(SourcePromiseInductiveWorker.expanded result)good=
 SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot final)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts At Selected Good Worker Published Checked Later.
 pose proof(SourcePromiseInductiveWorker.returned mode fuel pins ds hash parts key d p states events result computed Parts At Selected Good Worker)as Computed.
 assert(Actual:SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts computed owner key=Some published).
 { unfold SourceDiagnosticPromiseView.publish;rewrite Computed;exact Published. }
 pose proof(SourcePromiseQueryProgram.trace hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)SourcePromiseInductiveWorker.Result
 (p CachedState.empty)states events result computed Worker)as ReadTrace.
 pose proof(proj1(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot states computed
 (SourceDeferredPromiseTrace.progress hash _ states events computed ReadTrace)Good))as ComputedGood.
 pose proof(SourcePromiseArrayHistory.publish SourceDeferredPromiseLookup.Slot owner key _ computed published Published)as PublishRun.
 pose proof(proj1(SourcePromiseArrayHistory.history SourceDeferredPromiseLookup.Slot computed published PublishRun ComputedGood))as PublishedGood.
 pose proof(SourcePromiseSlotProgram.history bool _ published good checked Checked)as CheckRun.
 assert(Future:SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot computed final).
 { eapply append;[exact PublishRun|eapply append;[exact CheckRun|exact Later]]. }
 pose proof(SourcePromiseInductiveWorker.stable mode fuel pins ds hash parts key d p states events result computed final Parts At Selected Good Worker Future)as FinalResult.
 pose proof(SourcePromiseCommitQueries.retained ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourcePublishedCommit.counters ds hash parts)key(SourcePromiseInductiveWorker.expanded result)published good checked final Checked PublishedGood Later)as FinalGood.
 rewrite SourceDiagnosticPromiseReadTrace.snapshot in FinalGood.
 split;[exact Actual|unfold SourceDiagnosticInstallPacket.computed].
 change(SourceDiagnosticInstallPacket.make key(SourcePromiseInductiveWorker.expanded result)good=
 SourceDiagnosticInstallPacket.make key(SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts final key)
 (SourceDiagnosticWorkerResult.goodB ds hash(SourcePredictionLookup.actual ds hash parts)(SourceDiagnosticPromiseView.snapshot final)
 (SourcePublishedCommit.counters ds hash parts)key(SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts final key))).
 rewrite FinalResult,FinalGood;reflexivity.
Qed.
End Program.
End SourcePromiseInductivePacket.
Print Assumptions SourcePromiseInductivePacket.complete.
