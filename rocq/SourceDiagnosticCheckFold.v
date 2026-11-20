(** Complete ordered checking after installation with full source errors.
    Recursive core correspondence is pointwise and explicit. The rich core
    and immediate declaration knot must be constructed before this replaces
    the checked executable; no successful core result is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex CachedState CachedPending CachedExecutable CachedInstallDriver
 SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticState SourceDiagnosticCore SourceDiagnosticValues
 SourceDiagnosticInstall SourceDiagnosticInstallFold.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticCheckFold.
Module R:=SourceDiagnosticResult.
Module F:=SourceDiagnosticFailure.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Definition pending(core:SourceIndex.Indexed->C.CoreFns)fe pc:=S.bind S.flush(fun _=>
 let view:=SourceIndex.restrictTo fe(CachedPending.visibility pc)in
 SourceDiagnosticValues.group(core view)view(CachedPending.group pc)).
Definition fresh core fe pc:F.Result unit:=match pending core fe pc CachedState.empty with
 |inl error=>inl(F.CheckFailure error(CachedPending.position pc))|inr _=>inr tt end.
Fixpoint walk core fe pcs:F.Result unit:=match pcs with []=>inr tt|pc::rest=>match fresh core fe pc with
 |inl error=>inl error|inr _=>walk core fe rest end end.
Definition checkDecls immediate core ds:F.Result Env:=
 match SourceDiagnosticInstallFold.install immediate ds CachedInstallDriver.initial with
 |inl error=>inl error|inr p=>match walk core(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)with
 |inl error=>inl error|inr _=>inr(SourceIndex.environment(CachedInstallDriver.environment p))end end.
Section CoreCorrespondence.
Variables(mode:CheckMode)(core:SourceIndex.Indexed->C.CoreFns).
Hypothesis related:forall fe,C.Related(core fe)(CachedExecutable.core mode fe).
Theorem pending_refines fe pc:S.Refines(pending core fe pc)(CachedPending.check mode fe pc).
Proof.
 unfold pending,CachedPending.check;apply S.bind_refines;[apply S.flush_refines|intro;apply SourceDiagnosticValues.group_refines;apply related].
Qed.
Theorem fresh_erasure fe pc:F.eraseResult(fresh core fe pc)=CachedPending.fresh mode fe pc.
Proof.
 unfold fresh,CachedPending.fresh;rewrite <-(pending_refines fe pc CachedState.empty).
 unfold S.erase;destruct(pending core fe pc CachedState.empty)as[error|[[]post]];reflexivity.
Qed.
Theorem walk_erasure fe pcs:F.eraseResult(walk core fe pcs)=CachedPending.walk mode fe pcs.
Proof.
 induction pcs as[|pc rest IH];[reflexivity|].
 cbn[walk CachedPending.walk];rewrite <-fresh_erasure;destruct(fresh core fe pc);[reflexivity|exact IH].
Qed.
Theorem complete_erasure immediate ds:F.eraseResult(checkDecls immediate core ds)=
 CachedInstallDriver.checkDecls(SourceDiagnosticInstall.eraseImmediate immediate)mode ds.
Proof.
 unfold checkDecls,CachedInstallDriver.checkDecls;rewrite <-SourceDiagnosticInstallFold.fold_erasure.
 destruct(SourceDiagnosticInstallFold.install immediate ds CachedInstallDriver.initial)as[error|p];[reflexivity|].
 cbn[F.eraseResult];rewrite <-walk_erasure;destruct(walk core(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p));reflexivity.
Qed.
End CoreCorrespondence.
End SourceDiagnosticCheckFold.
Print Assumptions SourceDiagnosticCheckFold.complete_erasure.
