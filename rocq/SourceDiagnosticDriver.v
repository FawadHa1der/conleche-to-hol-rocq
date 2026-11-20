(** Connect the constructed full rich core to the actual two-phase driver.
    No recursive-core correspondence hypothesis remains. The immediate
    declaration/inductive implementation is still an explicit parameter. *)
From ConLeche Require Import Syntax SourceIndex CachedPending CachedInstallDriver
 SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticState SourceDiagnosticValues
 SourceDiagnosticInstall SourceDiagnosticCheckFold SourceDiagnosticExecutable.
Unset Implicit Arguments.
Module SourceDiagnosticDriver.
Module R:=SourceDiagnosticResult.
Module F:=SourceDiagnosticFailure.
Module S:=SourceDiagnosticState.
Definition pending mode:=SourceDiagnosticCheckFold.pending(SourceDiagnosticExecutable.core mode).
Definition checkDecls mode immediate:=SourceDiagnosticCheckFold.checkDecls immediate(SourceDiagnosticExecutable.core mode).
Theorem pending_refines mode fe pc:S.Refines(pending mode fe pc)(CachedPending.check mode fe pc).
Proof. apply SourceDiagnosticCheckFold.pending_refines;intro view;apply SourceDiagnosticExecutable.core_related. Qed.
Theorem check_erasure mode immediate ds:F.eraseResult(checkDecls mode immediate ds)=
 CachedInstallDriver.checkDecls(SourceDiagnosticInstall.eraseImmediate immediate)mode ds.
Proof. apply SourceDiagnosticCheckFold.complete_erasure;intro view;apply SourceDiagnosticExecutable.core_related. Qed.
Theorem acceptance mode immediate ds env:checkDecls mode immediate ds=inr env<->
 CachedInstallDriver.checkDecls(SourceDiagnosticInstall.eraseImmediate immediate)mode ds=inr env.
Proof.
 rewrite <-check_erasure;unfold F.eraseResult;destruct(checkDecls mode immediate ds);split;intro Equal;try discriminate;inversion Equal;reflexivity.
Qed.
Theorem pending_acceptance mode fe pc s post:pending mode fe pc s=inr(tt,post)<->CachedPending.check mode fe pc s=inr(tt,post).
Proof.
 rewrite <-(pending_refines mode fe pc s);unfold S.erase;split.
 - intro Equal;rewrite Equal;reflexivity.
 - apply R.accepted.
Qed.
End SourceDiagnosticDriver.
Print Assumptions SourceDiagnosticDriver.check_erasure.
Print Assumptions SourceDiagnosticDriver.acceptance.
