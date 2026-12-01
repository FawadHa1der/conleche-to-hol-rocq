(** Local installation changes can be projected into any later actual
    promise snapshot without executing additional dependency queries. *)
From ConLeche Require Import SourceIndex CachedState SourceDiagnosticResult SourceDiagnosticState
 SourcePromiseState SourcePromiseMappedState SourcePromiseCoreRun SourcePromiseQueryProgram
 SourcePromiseArrayHistory SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourcePromiseMappedRun.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module Q:=SourcePromiseQueryProgram.
Module M:=SourcePromiseMappedState.
Theorem stable A B(check:S.CheckCM A)(source:SourceIndex.Indexed->SourceDiagnosticState.CheckCM B)
 (mapping:SourceIndex.Indexed->A->B)hash base below cache states events result mid out:
 (forall fe,M.Mapped A B fe(mapping fe)check(source fe))->
 Q.Runs hash base below(R.Result(A*CachedState.CState))(check cache)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 source(SourcePromiseCoreRun.view hash base out below)cache=
 M.project A B(mapping(SourcePromiseCoreRun.view hash base out below))result.
Proof.
 intros Same Run Good Later.
 pose proof(SourcePromiseCoreRun.stable A check(fun fe=>S.interpret fe check)
 hash base below cache states events result mid out(fun fe cache=>eq_refl)Run Good Later)as Exact.
 rewrite<-(Same(SourcePromiseCoreRun.view hash base out below)cache),Exact;reflexivity.
Qed.
End SourcePromiseMappedRun.
Print Assumptions SourcePromiseMappedRun.stable.
