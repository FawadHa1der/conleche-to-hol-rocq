(** Actual diagnostic worker results agree with serial installation on
    every accepted output and erased failure/position. For separable value
    records the full diagnostic equality is also proved. Equal diagnostic
    text for nonseparable immediate failures remains a distinct obligation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceIndexDelta SourceDeferredView SourceWorkerView SourcePins
 CachedInstallDriver SourceRecordInstall SourceRecordCommit SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticFailure
 SourceDiagnosticInstall SourceDiagnosticInstallFold SourceDiagnosticImmediateDriver SourceDiagnosticComplete
 SourceDiagnosticValueInstall SourceDiagnosticValueSerial SourceDiagnosticRecordInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticRecordCommit.
Module R:=SourceDiagnosticResult.
Module F:=SourceDiagnosticFailure.
Module D:=CachedInstallDriver.
Module I:=SourceDiagnosticRecordInstall.
Definition commit i fe pend(result:R.Result SourceRecordInstall.Output):F.Result D.Accumulator:=
 match result with
 |inl e=>inl(F.CheckFailure e i)
 |inr(L,Q,vg)=>inr(D.mkAccumulator(S i)(SourceIndexDelta.pushDelta L Q fe)
   (SourceRecordInstall.pushPending pend i(SourceIndex.visibleBelow fe)vg))end.
Theorem commit_erase i fe pend result:F.eraseResult(commit i fe pend result)=SourceRecordCommit.commit i fe pend(R.erase result).
Proof. destruct result as[error|[[L Q]vg]];reflexivity. Qed.
Theorem declaration_erase mode fuel pins p d:
 F.eraseResult(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)p d)=
 D.declStep(SourceRecordInstall.immediate mode fuel pins)p d.
Proof.
 rewrite SourceDiagnosticInstallFold.step_erasure.
 apply SourceDiagnosticImmediateDriver.declaration_same;intros fe record state.
 exact(SourceDiagnosticComplete.step_refines mode fuel pins fe record state).
Qed.
Theorem erased_exact mode fuel pins hash B slots fe i pend d:
 SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 F.eraseResult(SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d)=
 F.eraseResult(commit i fe pend(I.installStep mode fuel pins(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d)).
Proof.
 intros Below Agree Pin;rewrite declaration_erase,commit_erase,I.erase.
 exact(SourceRecordCommit.exact_step mode fuel pins hash B slots fe i pend d Below Agree Pin).
Qed.
Theorem accepted_iff mode fuel pins hash B slots fe i pend d out:
 SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 (SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d=inr out<->
 commit i fe pend(I.installStep mode fuel pins(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d)=inr out).
Proof.
 intros Below Agree Pin;rewrite <-(F.accepted _ _ out),<-(F.accepted _ _ out).
 rewrite(erased_exact mode fuel pins hash B slots fe i pend d Below Agree Pin);reflexivity.
Qed.
Theorem value_exact mode fuel pins hash B slots fe i pend d result:
 SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 SourceDiagnosticValueInstall.valueStep(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d=Some result->
 SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d=
 commit i fe pend(I.installStep mode fuel pins(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d).
Proof.
 intros Agree Pin Value;unfold I.installStep;rewrite Value;destruct result as[error|[ci vg]].
 - exact(SourceDiagnosticValueSerial.commit_error _ _ _ _ _ _ _ _ _ Agree Pin Value).
 - exact(SourceDiagnosticValueSerial.commit _ _ _ _ _ _ _ _ _ _ Agree Pin Value).
Qed.
End SourceDiagnosticRecordCommit.
Print Assumptions SourceDiagnosticRecordCommit.erased_exact.
Print Assumptions SourceDiagnosticRecordCommit.accepted_iff.
Print Assumptions SourceDiagnosticRecordCommit.value_exact.
