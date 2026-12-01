(** Every completed whole-worker computation agrees with the source
    installer in any later actual promise state. The below-bound index
    and empty local environment are derived from the worker view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceWorkerView SourceRecordInstall
 SourceDiagnosticRecordInstall SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult
 SourcePromiseWorkerProgram SourcePromiseCoreRun SourcePromiseQueryProgram SourcePromiseQueryStability SourcePromiseArrayHistory
 SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePredictionLookup SourcePredictionCounters
 SourceSkelCounters SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseWorker.
Module Q:=SourcePromiseQueryProgram.
Theorem install mode fuel pins hash base below d states events result mid out:
 Q.Runs hash base below SourcePromiseWorkerProgram.Result(SourcePromiseWorkerProgram.program mode fuel pins d)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticRecordInstall.installStep mode fuel pins(SourcePromiseCoreRun.view hash base out below)d=result.
Proof.
 intros Run Good Later;rewrite<-SourcePromiseWorkerProgram.exact;[|apply SourceWorkerView.below|reflexivity].
 transitivity(Q.interpret SourcePromiseWorkerProgram.Result(SourcePromiseWorkerProgram.program mode fuel pins d)
 (SourceDeferredBase.find hash base(SourceDeferredPromiseTrace.snapshot out)below)
 (SourceDeferredBase.findTable hash base(SourceDeferredPromiseTrace.snapshot out)below)).
 - apply Q.congruent;[intro;apply SourceWorkerView.find|intro;apply SourceWorkerView.raw].
 - eapply SourcePromiseQueryStability.completed;[exact Run|exact Good|exact Later].
Qed.
Theorem stable mode fuel pins ds hash parts key d states events result mid out:
 0<parts->nth_error ds key=Some d->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 SourcePromiseWorkerProgram.Result(SourcePromiseWorkerProgram.program mode fuel pins d)states events result mid->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=result.
Proof.
 intros Parts At Good Run Later;assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceDiagnosticPromiseView.worker,SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside),<-SourceDiagnosticPromiseReadTrace.snapshot.
 eapply install;[exact Run|exact Good|exact Later].
Qed.
Theorem returned mode fuel pins ds hash parts key d states events result out:
 0<parts->nth_error ds key=Some d->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 SourcePromiseWorkerProgram.Result(SourcePromiseWorkerProgram.program mode fuel pins d)states events result out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=result.
Proof. intros Parts At Good Run;eapply stable;[exact Parts|exact At|exact Good|exact Run|constructor]. Qed.
End SourcePromiseWorker.
