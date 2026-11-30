(** Actual separable worker computation is derived from its executed
    deferred queries, with arbitrary promise progress between them.
    Its own following publication preserves this computed result.
    No all-earlier-promises-resolved or canonical-prefix premise occurs;
    immediate native/basis/quotient/inductive branches remain separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseQueryProgram SourcePromiseValueQueries SourceDiagnosticResult
 SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult SourceDiagnosticRecordInstall
 SourcePredictionLookup SourcePredictionCounters SourceSkelCounters SourcePublishedCommit
 SourcePromiseArrayHistory SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePromiseOwnPublicationView
 SourceDiagnosticInstallPublication SourceDiagnosticInstallPacket SourcePromiseSlots.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseOrdinaryWorker.
Definition expanded(result:SourceDiagnosticResult.Result SourcePromiseValueQueries.Output):
 SourceDiagnosticInstallPacket.Result:=match result with
 |inl error=>inl error|inr(ci,group)=>inr([ci],[],Some group)end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat).
Theorem returned key d states events result out:0<parts->nth_error ds key=Some d->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)(option(SourceDiagnosticResult.Result SourcePromiseValueQueries.Output))
 (SourcePromiseValueQueries.valueStep d)states events(Some result)out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=expanded result.
Proof.
 intros Parts At Good Run;assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceDiagnosticPromiseView.worker,SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside).
 unfold SourceDiagnosticRecordInstall.installStep;rewrite<-SourceDiagnosticPromiseReadTrace.snapshot.
 rewrite(SourcePromiseValueQueries.completed hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)d states events(Some result)out Run Good).
 destruct result as[error|[ci group]];reflexivity.
Qed.
Theorem published key d states events result resolved owner next:0<parts->nth_error ds key=Some d->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseQueryProgram.Runs hash(SourcePredictionLookup.actual ds hash parts)
 (SourceSkelCounters.predictedEnd(firstn key ds)0)(option(SourceDiagnosticResult.Result SourcePromiseValueQueries.Output))
 (SourcePromiseValueQueries.valueStep d)states events(Some result)resolved->
 SourcePromiseSlots.publish SourceDiagnosticPromiseView.Slot owner key(SourceDiagnosticWorkerResult.slotOfRes(expanded result))resolved=Some next->
 SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts resolved owner key=Some next /\
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts next key=expanded result /\
 SourceDiagnosticInstallPublication.packet mode fuel pins ds hash parts resolved next key=
 SourceDiagnosticInstallPacket.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
 (SourceDiagnosticPromiseView.snapshot next)(SourcePublishedCommit.counters ds hash parts)key.
Proof.
 intros Parts At Good Run Published;pose proof(returned key d states events result resolved Parts At Good Run)as Computed.
 assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 assert(Actual:SourceDiagnosticPromiseView.publish mode fuel pins ds hash parts resolved owner key=Some next).
 { unfold SourceDiagnosticPromiseView.publish;rewrite Computed;exact Published. }
 split;[exact Actual|split].
 - rewrite<-(SourcePromiseOwnPublicationView.worker mode fuel pins ds hash parts resolved next owner key _ Parts Inside Published);exact Computed.
 - eapply SourcePromiseOwnPublicationView.packet;[exact Parts|exact Inside|exact Actual].
Qed.
End Program.
End SourcePromiseOrdinaryWorker.
Print Assumptions SourcePromiseOrdinaryWorker.returned.
Print Assumptions SourcePromiseOrdinaryWorker.published.
