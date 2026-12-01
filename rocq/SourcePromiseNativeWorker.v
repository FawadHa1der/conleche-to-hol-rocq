(** Actual native definition and compiler-trust opaque checking are
    connected through the complete recursive core to the full worker
    result in any later actual promise history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow CachedState SourceWorkerView SourceRecordInstall
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticComplete SourceDiagnosticImmediate SourceDiagnosticRecordInstall
 SourceDiagnosticValueInstall SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult
 SourcePromiseState SourcePromiseCore SourcePromiseExecutable SourcePromiseNativeInstall SourcePromiseLocalIndex
 SourcePromiseMappedState SourcePromiseBelowRun SourcePromiseCoreRun SourcePromiseQueryProgram SourcePromiseArrayHistory
 SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePredictionLookup SourcePredictionCounters
 SourceSkelCounters SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseNativeWorker.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module Q:=SourcePromiseQueryProgram.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Definition Result:=R.Result(list ConstantInfo*CachedState.CState).
Definition expanded(result:Result):R.Result SourceRecordInstall.Output:=match result with
 |inl error=>inl error|inr(added,_)=>R.ret(rev added,[],None)end.
Theorem entry_same mode fuel pins fe d check:SourcePromiseNativeInstall.program mode fuel pins d=Some check->SourceIndexBelow.Below fe->
 M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)check(SourceDiagnosticComplete.step mode fuel pins fe d).
Proof. intros Selected Below;exact(proj2(SourcePromiseNativeInstall.selected mode fuel pins fe d check Selected)Below). Qed.
Theorem install mode fuel pins hash base below d check states events result mid out:
 SourcePromiseNativeInstall.program mode fuel pins d=Some check->
 Q.Runs hash base below Result(check CachedState.empty)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticRecordInstall.installStep mode fuel pins(SourcePromiseCoreRun.view hash base out below)d=expanded result.
Proof.
 intros Selected Run Good Later.
 pose proof(SourcePromiseBelowRun.stable (list ConstantInfo)SourceIndex.Indexed check
 (fun fe=>SourceDiagnosticComplete.step mode fuel pins fe d)L.extend
 hash base below CachedState.empty states events result mid out
 (fun fe=>entry_same mode fuel pins fe d check Selected)Run Good Later)as Exact.
 unfold SourceDiagnosticRecordInstall.installStep.
 rewrite(proj1(SourcePromiseNativeInstall.selected mode fuel pins(SourcePromiseCoreRun.view hash base out below)d check Selected)).
 rewrite Exact;destruct result as[error|[added after]];[reflexivity|].
 cbn[M.project R.bind R.ret expanded].
 rewrite L.constants,L.tables;unfold SourcePromiseCoreRun.view;cbn[SourceWorkerView.make SourceIndex.environment env_consts env_tables];rewrite app_nil_r;reflexivity.
Qed.
Theorem stable mode fuel pins ds hash parts key d check states events result mid out:
 0<parts->nth_error ds key=Some d->SourcePromiseNativeInstall.program mode fuel pins d=Some check->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 Result(check CachedState.empty)states events result mid->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=expanded result.
Proof.
 intros Parts At Selected Good Run Later;assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceDiagnosticPromiseView.worker,SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside),<-SourceDiagnosticPromiseReadTrace.snapshot.
 eapply install;[exact Selected|exact Run|exact Good|exact Later].
Qed.
Theorem returned mode fuel pins ds hash parts key d check states events result out:
 0<parts->nth_error ds key=Some d->SourcePromiseNativeInstall.program mode fuel pins d=Some check->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 Result(check CachedState.empty)states events result out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=expanded result.
Proof. intros Parts At Selected Good Run;eapply stable;[exact Parts|exact At|exact Selected|exact Good|exact Run|constructor]. Qed.
End SourcePromiseNativeWorker.
Print Assumptions SourcePromiseNativeWorker.entry_same.
Print Assumptions SourcePromiseNativeWorker.stable.
Print Assumptions SourcePromiseNativeWorker.returned.
