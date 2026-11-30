(** The result of an actual ordinary worker remains its exact rich
    result in every later promise view. Unqueried unresolved promises
    can resolve meanwhile; only the actual completed reads matter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseQueryProgram SourcePromiseQueryStability SourcePromiseValueQueries
 SourcePromiseOrdinaryWorker SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace
 SourcePromiseArrayHistory SourceWorkerView SourceDiagnosticValueInstall SourceDiagnosticResult
 SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult SourceDiagnosticRecordInstall
 SourcePredictionLookup SourcePredictionCounters SourceSkelCounters SourcePublishedCommit.
Unset Implicit Arguments.
Module SourcePromiseOrdinaryStable.
Theorem value hash base below d states events result mid out:
 SourcePromiseQueryProgram.Runs hash base below(option(SourceDiagnosticResult.Result SourcePromiseValueQueries.Output))
 (SourcePromiseValueQueries.valueStep d)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticValueInstall.valueStep(SourceWorkerView.make hash base(SourceDeferredPromiseTrace.snapshot out)below)d=result.
Proof.
 intros Run Good Later;rewrite<-SourcePromiseValueQueries.exact.
 transitivity(SourcePromiseQueryProgram.interpret(option(SourceDiagnosticResult.Result SourcePromiseValueQueries.Output))
 (SourcePromiseValueQueries.valueStep d)(SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply SourcePromiseQueryProgram.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply SourcePromiseQueryStability.completed;[exact Run|exact Good|exact Later].
Qed.
Theorem worker mode fuel pins ds hash parts key d states events result mid out:0<parts->nth_error ds key=Some d->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)(option(SourceDiagnosticResult.Result SourcePromiseValueQueries.Output))
 (SourcePromiseValueQueries.valueStep d)states events(Some result)mid->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=SourcePromiseOrdinaryWorker.expanded result.
Proof.
 intros Parts At Good Run Later;assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceDiagnosticPromiseView.worker,SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside).
 unfold SourceDiagnosticRecordInstall.installStep;rewrite<-SourceDiagnosticPromiseReadTrace.snapshot.
 rewrite(value hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 d states events(Some result)mid out Run Good Later);destruct result as[error|[ci group]];reflexivity.
Qed.
End SourcePromiseOrdinaryStable.
Print Assumptions SourcePromiseOrdinaryStable.worker.
