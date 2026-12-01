(** Completed actual basis queries determine the entire installed worker
    result in every later promise snapshot, including pinned inductives
    and quotient-soundness axioms. Only reads that really completed are
    used; no assumption resolves the entire preceding prefix. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceWorkerView SourcePromiseQueryProgram
 SourcePromiseQueryStability SourcePromiseBasisQueries SourcePromiseBasisInstall
 SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePromiseArrayHistory
 SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult
 SourceDiagnosticRecordInstall SourcePredictionLookup SourcePredictionCounters SourceSkelCounters SourcePublishedCommit.
Unset Implicit Arguments.
Module SourcePromiseBasisWorker.
Module Q:=SourcePromiseQueryProgram.
Module B:=SourcePromiseBasisQueries.
Module I:=SourcePromiseBasisInstall.
Theorem install mode fuel pins hash base below d p states events result mid out:
 I.program d=Some p->Q.Runs hash base below B.Result p states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticRecordInstall.installStep mode fuel pins(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)d=I.expanded result.
Proof.
 intros Selected Run Good Later;rewrite(I.source mode fuel pins _ d p Selected(SourceWorkerView.below _ _ _ _)eq_refl).
 f_equal;transitivity(Q.interpret B.Result p(SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply SourcePromiseQueryStability.completed;[exact Run|exact Good|exact Later].
Qed.
Theorem stable mode fuel pins ds hash parts key d p states events result mid out:
 0<parts->nth_error ds key=Some d->I.program d=Some p->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 B.Result p states events result mid->SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=I.expanded result.
Proof.
 intros Parts At Selected Good Run Later;assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceDiagnosticPromiseView.worker,SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside),<-SourceDiagnosticPromiseReadTrace.snapshot.
 eapply install;[exact Selected|exact Run|exact Good|exact Later].
Qed.
Theorem returned mode fuel pins ds hash parts key d p states events result out:
 0<parts->nth_error ds key=Some d->I.program d=Some p->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)B.Result p states events result out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=I.expanded result.
Proof. intros Parts At Selected Good Run;eapply stable;[exact Parts|exact At|exact Selected|exact Good|exact Run|constructor]. Qed.
End SourcePromiseBasisWorker.
Print Assumptions SourcePromiseBasisWorker.stable.
Print Assumptions SourcePromiseBasisWorker.returned.
