(** Every actual worker install result commits to exactly the serial
    declaration step. Successful and failing records are both covered;
    worker output deltas are recovered from its actual empty environment. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall SourceIndex SourceIndexBelow SourceIndexDelta SourceIndexTwin
 SourcePushedFrom SourceDeferredView SourceWorkerView SourceDeltaEffects SourcePins CachedState CachedPending
 CachedInstallDriver CachedRelRun CachedTwinImmediate SourceValueInstall SourceRecordInstall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRecordCommit.
Import BlockInstallation CachedState SourceRecordInstall.
Definition commit i fe pend(result:Result Output):CachedPending.Result CachedInstallDriver.Accumulator:=
 match result with
 |inl e=>inl(CachedPending.CheckFailure e i)
 |inr(L,Q,vg)=>inr(CachedInstallDriver.mkAccumulator(S i)(SourceIndexDelta.pushDelta L Q fe)
   (pushPending pend i(SourceIndex.visibleBelow fe)vg))end.
Theorem exact_step mode fuel pins hash B slots fe i pend d:
 SourceIndexBelow.Below fe->SourceDeferredView.Agrees hash B slots fe->SourcePins.andPinOk d=true->
 CachedInstallDriver.declStep(immediate mode fuel pins)(CachedInstallDriver.mkAccumulator i fe pend)d=
 commit i fe pend(installStep mode fuel pins(SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe))d).
Proof.
 intros Below Agree Pin;set(W:=SourceWorkerView.make hash B slots(SourceIndex.visibleBelow fe)).
 pose proof(SourceIndexTwin.worker hash B slots fe Below Agree)as Twin.
 unfold installStep;destruct(SourceValueInstall.valueStep W d)as[[e|[ci vg]]|]eqn:Value.
 - exact(SourceValueInstall.commit_error(immediate mode fuel pins)hash B slots fe i pend d e Agree Pin Value).
 - exact(SourceValueInstall.commit(immediate mode fuel pins)hash B slots fe i pend d ci vg Agree Pin Value).
 - pose proof(CachedTwinImmediate.step mode fuel pins W fe d Twin empty)as Runs.
   destruct Runs as[[error[X Y]]|[x[y[out[X[Y Pushed]]]]]].
   + unfold immediate at 2;rewrite X;unfold commit,CachedInstallDriver.declStep;rewrite Pin.
     cbn[CachedInstallDriver.position CachedInstallDriver.environment CachedInstallDriver.pendingChecks].
     rewrite(none(immediate mode fuel pins)i fe pend W d Value).
     unfold CachedInstallDriver.keep,bindC,immediate;rewrite Y;reflexivity.
   + unfold immediate at 2;rewrite X.
     destruct Pushed as[L[Q[HX HY]]];rewrite HX;cbn[ret fst snd];unfold W.
     rewrite(proj1(SourceDeltaEffects.worker hash B slots(SourceIndex.visibleBelow fe)L Q)),
       (proj2(SourceDeltaEffects.worker hash B slots(SourceIndex.visibleBelow fe)L Q)).
     unfold commit,CachedInstallDriver.declStep;rewrite Pin.
     cbn[CachedInstallDriver.position CachedInstallDriver.environment CachedInstallDriver.pendingChecks].
     rewrite(none(immediate mode fuel pins)i fe pend W d Value).
     unfold CachedInstallDriver.keep,bindC,immediate;rewrite Y,HY;reflexivity.
Qed.
End SourceRecordCommit.
Print Assumptions SourceRecordCommit.exact_step.
