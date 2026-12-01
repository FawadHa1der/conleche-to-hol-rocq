(** The actual worker snapshot supplies its proved below-bound index
    invariant. Local overlay programs therefore need no caller-supplied
    indexed-environment assumption at their completed execution boundary. *)
From ConLeche Require Import SourceIndex SourceIndexBelow SourceWorkerView CachedState SourceDiagnosticResult SourceDiagnosticState
 SourcePromiseState SourcePromiseMappedState SourcePromiseCoreRun SourcePromiseQueryProgram
 SourcePromiseArrayHistory SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourcePromiseBelowRun.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module Q:=SourcePromiseQueryProgram.
Module M:=SourcePromiseMappedState.
Theorem stable A B(check:S.CheckCM A)(source:SourceIndex.Indexed->SourceDiagnosticState.CheckCM B)
 (mapping:SourceIndex.Indexed->A->B)hash base below cache states events result mid out:
 (forall fe,SourceIndexBelow.Below fe->M.Mapped A B fe(mapping fe)check(source fe))->
 Q.Runs hash base below(R.Result(A*CachedState.CState))(check cache)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 source(SourcePromiseCoreRun.view hash base out below)cache=
 M.project A B(mapping(SourcePromiseCoreRun.view hash base out below))result.
Proof.
 intros Same Run Good Later.
 pose proof(SourcePromiseCoreRun.stable A check(fun fe=>S.interpret fe check)
 hash base below cache states events result mid out(fun fe cache=>eq_refl)Run Good Later)as Exact.
 pose proof(Same(SourcePromiseCoreRun.view hash base out below)(SourceWorkerView.below _ _ _ _))as At.
 rewrite<-(At cache),Exact;reflexivity.
Qed.
End SourcePromiseBelowRun.
Print Assumptions SourcePromiseBelowRun.stable.
