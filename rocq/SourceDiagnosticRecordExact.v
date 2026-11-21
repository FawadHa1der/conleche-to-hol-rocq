(** Full rich worker/serial record equality, including nonseparable
    immediate failures. The concrete checker supplies both runs; shared
    push history recovers the worker delta from its actual empty store. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax CoreNative SourceTrustStage SourceIndex SourceIndexBelow SourceIndexTwin
 SourceIndexDelta SourcePushedFrom SourceDeferredView SourceWorkerView SourceDeltaEffects SourcePins CachedState
 CachedInstallDriver SourceRecordInstall SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticFailure
 SourceDiagnosticInstall SourceDiagnosticInstallFold SourceDiagnosticComplete SourceDiagnosticValueInstall
 SourceDiagnosticValueSerial SourceDiagnosticRecordInstall SourceDiagnosticRecordCommit SourceDiagnosticTwinImmediate.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticRecordExact.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module I:=SourceDiagnosticInstall.
Module V:=SourceDiagnosticValueInstall.
Module D:=CachedInstallDriver.
Module W:=SourceDiagnosticRecordInstall.
Module C:=SourceDiagnosticRecordCommit.
Theorem none immediate i fe pend worker d:V.valueStep worker d=None->
 I.step immediate i fe pend d=I.keep immediate fe pend d.
Proof.
 destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];
 cbn[V.valueStep I.step];try(intro;reflexivity);try discriminate.
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[intro;reflexivity|discriminate].
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames);[intro;reflexivity|discriminate].
Qed.
Theorem exact_step mode fuel pins hash B slots fe i pend d:
 SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 SourceDiagnosticInstallFold.declStep(SourceDiagnosticComplete.step mode fuel pins)(D.mkAccumulator i fe pend)d=
 C.commit i fe pend(W.installStep mode fuel pins(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d).
Proof.
 intros Below Agree Pin;set(worker:=SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe)).
 pose proof(SourceIndexTwin.worker hash B slots fe Below Agree)as Twin.
 unfold W.installStep;destruct(V.valueStep worker d)as[[error|[ci vg]]|]eqn:Value.
 - exact(SourceDiagnosticValueSerial.commit_error(SourceDiagnosticComplete.step mode fuel pins)hash B slots fe i pend d error Agree Pin Value).
 - exact(SourceDiagnosticValueSerial.commit(SourceDiagnosticComplete.step mode fuel pins)hash B slots fe i pend d ci vg Agree Pin Value).
 - pose proof(SourceDiagnosticTwinImmediate.complete mode fuel pins worker fe d Twin CachedState.empty)as Runs.
   destruct Runs as[[error[X Y]]|[x[y[out[X[Y Pushed]]]]]].
   + rewrite X;unfold C.commit,SourceDiagnosticInstallFold.declStep;rewrite Pin.
     cbn[D.position D.environment D.pendingChecks].
     rewrite(none(SourceDiagnosticComplete.step mode fuel pins)i fe pend worker d Value).
     unfold I.keep,S.bind;rewrite Y;reflexivity.
   + rewrite X.
     destruct Pushed as[L[Q[HX HY]]];rewrite HX;cbn[R.ret fst snd];unfold worker.
     rewrite(proj1(SourceDeltaEffects.worker hash B slots(SourceIndex.visibleBelow fe)L Q)),
       (proj2(SourceDeltaEffects.worker hash B slots(SourceIndex.visibleBelow fe)L Q)).
     unfold C.commit,SourceDiagnosticInstallFold.declStep;rewrite Pin.
     cbn[D.position D.environment D.pendingChecks].
     rewrite(none(SourceDiagnosticComplete.step mode fuel pins)i fe pend worker d Value).
     unfold I.keep,S.bind;rewrite Y,HY;reflexivity.
Qed.
End SourceDiagnosticRecordExact.
Print Assumptions SourceDiagnosticRecordExact.exact_step.
