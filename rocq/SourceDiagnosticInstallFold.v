(** Complete source phase-A traversal with full errors and positions. Its
    computed erasure is the existing install fold for the erased immediate
    checker, including And-pin precedence and the exact first failure. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePins CachedState CachedInstallDriver SourceDiagnosticState
 SourceDiagnosticResult SourceDiagnosticFailure SourceDiagnosticInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticInstallFold.
Module R:=SourceDiagnosticResult.
Module F:=SourceDiagnosticFailure.
Module I:=SourceDiagnosticInstall.
Definition declStep immediate(p:CachedInstallDriver.Accumulator)d:F.Result CachedInstallDriver.Accumulator:=
 if SourcePins.andPinOk d then
 match I.step immediate(CachedInstallDriver.position p)(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)d CachedState.empty with
 |inl e=>inl(F.CheckFailure e(CachedInstallDriver.position p))
 |inr((fe,pend),_)=>inr(CachedInstallDriver.mkAccumulator(S(CachedInstallDriver.position p))fe pend)end
 else inl(F.AndPinFailure(CachedInstallDriver.position p)).
Fixpoint install immediate ds p:F.Result CachedInstallDriver.Accumulator:=match ds with
 |[]=>inr p|d::rest=>match declStep immediate p d with inl e=>inl e|inr next=>install immediate rest next end end.
Theorem step_erasure immediate p d:F.eraseResult(declStep immediate p d)=CachedInstallDriver.declStep(I.eraseImmediate immediate)p d.
Proof.
 unfold declStep,CachedInstallDriver.declStep;destruct(SourcePins.andPinOk d);[|reflexivity].
 rewrite <-(I.step_refines immediate(CachedInstallDriver.position p)(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)d CachedState.empty).
 unfold SourceDiagnosticState.erase;destruct(I.step immediate(CachedInstallDriver.position p)(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)d CachedState.empty)as[error|[[fe pend]post]];reflexivity.
Qed.
Theorem fold_erasure immediate ds:forall p,F.eraseResult(install immediate ds p)=CachedInstallDriver.install(I.eraseImmediate immediate)ds p.
Proof.
 induction ds as[|d rest IH];intro p;[reflexivity|].
 cbn[install CachedInstallDriver.install];rewrite <-step_erasure.
 destruct(declStep immediate p d);[reflexivity|apply IH].
Qed.
End SourceDiagnosticInstallFold.
Print Assumptions SourceDiagnosticInstallFold.fold_erasure.
