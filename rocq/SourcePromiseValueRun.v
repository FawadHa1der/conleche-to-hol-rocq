(** Actual value-group query executions use the complete recursive core.
    Their entire result stays correct in every later actual promise view. *)
From ConLeche Require Import Syntax CachedState SourceDiagnosticResult SourceDiagnosticValues SourceDiagnosticExecutable
 SourcePromiseState SourcePromiseValues SourcePromiseExecutable SourcePromiseCoreRun SourcePromiseQueryProgram
 SourcePromiseArrayHistory SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourcePromiseValueRun.
Module S:=SourcePromiseState.
Module R:=SourceDiagnosticResult.
Module Q:=SourcePromiseQueryProgram.
Definition group mode fuel g:=SourcePromiseValues.group(SourcePromiseExecutable.knot mode fuel)g.
Theorem same mode fuel fe g:S.Same fe(group mode fuel g)
 (SourceDiagnosticValues.group(SourceDiagnosticExecutable.knot mode fe fuel)fe g).
Proof. apply SourcePromiseValues.group_same;apply SourcePromiseExecutable.knot_related. Qed.
Theorem stable mode fuel g hash base below cache states events result mid out:
 Q.Runs hash base below(R.Result(unit*CachedState.CState))(group mode fuel g cache)states events result mid->
 SourcePromiseArrayHistory.Good SourceDeferredPromiseLookup.Slot states->
 SourcePromiseArrayHistory.Runs SourceDeferredPromiseLookup.Slot mid out->
 SourceDiagnosticValues.group
 (SourceDiagnosticExecutable.knot mode(SourcePromiseCoreRun.view hash base out below)fuel)
 (SourcePromiseCoreRun.view hash base out below)g cache=result.
Proof.
 intros Run Good Later;eapply(SourcePromiseCoreRun.stable unit(group mode fuel g)
 (fun fe=>SourceDiagnosticValues.group(SourceDiagnosticExecutable.knot mode fe fuel)fe g));
 [intro;apply same|exact Run|exact Good|exact Later].
Qed.
End SourcePromiseValueRun.
Print Assumptions SourcePromiseValueRun.stable.
