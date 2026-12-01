(** Every immediate axiom arm is connected to the actual complete worker:
    header/type recursion, standard/trust pins, sorryAx and Quot.sound.
    Actual completed reads determine the result in any later promise view. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedState SourceWorkerView SourceRecordInstall
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticComplete SourceDiagnosticImmediate SourceDiagnosticRecordInstall
 SourceDiagnosticValueInstall SourceDiagnosticPromiseView SourceDiagnosticPromiseReadTrace SourceDiagnosticWorkerResult
 SourcePromiseState SourcePromiseCore SourcePromiseExecutable SourcePromiseAxiom SourcePromiseLocalIndex
 SourcePromiseMappedState SourcePromiseMappedRun SourcePromiseCoreRun SourcePromiseQueryProgram SourcePromiseArrayHistory
 SourceDeferredBase SourceDeferredPromiseLookup SourceDeferredPromiseTrace SourcePredictionLookup SourcePredictionCounters
 SourceSkelCounters SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseAxiomWorker.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module Q:=SourcePromiseQueryProgram.
Module M:=SourcePromiseMappedState.
Module L:=SourcePromiseLocalIndex.
Definition Result:=R.Result(list ConstantInfo*CachedState.CState).
Definition program mode fuel cv:=S.bind S.flush(fun _=>SourcePromiseAxiom.check(SourcePromiseExecutable.knot mode fuel)cv).
Definition expanded(result:Result):R.Result SourceRecordInstall.Output:=match result with
 |inl error=>inl error|inr(added,_)=>R.ret(rev added,[],None)end.
Theorem entry_same mode fuel pins fe cv:M.Mapped (list ConstantInfo)SourceIndex.Indexed fe(L.extend fe)
 (program mode fuel cv)(SourceDiagnosticComplete.step mode fuel pins fe(DeclAxiom cv)).
Proof.
 unfold program,SourceDiagnosticComplete.step,SourceDiagnosticComplete.check,SourceDiagnosticImmediate.check.
 apply M.bind_same;[apply S.flush_same|intro;apply SourcePromiseAxiom.check_same;apply SourcePromiseExecutable.knot_related].
Qed.
Theorem install mode fuel pins hash base below cv states events result mid out:
 Q.Runs hash base below Result(program mode fuel cv CachedState.empty)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticRecordInstall.installStep mode fuel pins(SourcePromiseCoreRun.view hash base out below)(DeclAxiom cv)=expanded result.
Proof.
 intros Run Good Later.
 pose proof(SourcePromiseMappedRun.stable (list ConstantInfo)SourceIndex.Indexed(program mode fuel cv)
 (fun fe=>SourceDiagnosticComplete.step mode fuel pins fe(DeclAxiom cv))L.extend
 hash base below CachedState.empty states events result mid out
 (fun fe=>entry_same mode fuel pins fe cv)Run Good Later)as Exact.
 unfold SourceDiagnosticRecordInstall.installStep;cbn[SourceDiagnosticValueInstall.valueStep].
 rewrite Exact;destruct result as[error|[added after]];[reflexivity|].
 cbn[M.project R.bind R.ret expanded].
 rewrite L.constants,L.tables;unfold SourcePromiseCoreRun.view;cbn[SourceWorkerView.make SourceIndex.environment env_consts env_tables];rewrite app_nil_r;reflexivity.
Qed.
Theorem stable mode fuel pins ds hash parts key cv states events result mid out:
 0<parts->nth_error ds key=Some(DeclAxiom cv)->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 Result(program mode fuel cv CachedState.empty)states events result mid->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=expanded result.
Proof.
 intros Parts At Good Run Later;assert(Inside:key<length ds)by(apply nth_error_Some;rewrite At;discriminate).
 unfold SourceDiagnosticPromiseView.worker,SourceDiagnosticWorkerResult.workerRes,SourcePublishedCommit.counters.
 rewrite At,(SourcePredictionCounters.counter_at ds hash parts key Parts Inside),<-SourceDiagnosticPromiseReadTrace.snapshot.
 eapply install;[exact Run|exact Good|exact Later].
Qed.
Theorem returned mode fuel pins ds hash parts key cv states events result out:
 0<parts->nth_error ds key=Some(DeclAxiom cv)->SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 Q.Runs hash(SourcePredictionLookup.actual ds hash parts)(SourceSkelCounters.predictedEnd(firstn key ds)0)
 Result(program mode fuel cv CachedState.empty)states events result out->
 SourceDiagnosticPromiseView.worker mode fuel pins ds hash parts out key=expanded result.
Proof. intros Parts At Good Run;eapply stable;[exact Parts|exact At|exact Good|exact Run|constructor]. Qed.
End SourcePromiseAxiomWorker.
Print Assumptions SourcePromiseAxiomWorker.entry_same.
Print Assumptions SourcePromiseAxiomWorker.stable.
Print Assumptions SourcePromiseAxiomWorker.returned.
