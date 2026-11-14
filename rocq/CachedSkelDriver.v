(** Actual phase-A step and full serial declaration fold install exactly
    the source prediction skeleton, at every mode and finite core fuel. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceTrustStage SourceIndex SourcePins
 SourceInstallSkel SourceSkelPush SourceSkelAppend CachedState CachedYields CachedImmediate CachedBlockTail
 CachedInstallDriver CachedPending SourceRecordInstall CachedSkelImmediate.
Import ListNotations.
Unset Implicit Arguments.
Module CachedSkelDriver.
Import BlockInstallation CachedState CachedYields SourceInstallSkel.
Lemma kept mode fuel pins fe pend d:
 Yields(CachedInstallDriver.keep(SourceRecordInstall.immediate mode fuel pins)fe pend d)
 (fun q=>SourceSkelPush.skels(fst q)=declCSkels d(SourceSkelPush.skels fe)).
Proof.
 unfold CachedInstallDriver.keep; eapply bind_using;[apply CachedSkelImmediate.step|intros next Same].
 apply pure;exact Same.
Qed.
Theorem step mode fuel pins i fe pend d:
 Yields(CachedInstallDriver.step(SourceRecordInstall.immediate mode fuel pins)i fe pend d)
 (fun q=>SourceSkelPush.skels(fst q)=declCSkels d(SourceSkelPush.skels fe)).
Proof.
 destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];cbn[CachedInstallDriver.step];try apply kept.
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[apply kept|].
   apply CachedYields.bind;intro;apply pure;reflexivity.
 - apply CachedYields.bind;intro;apply CachedYields.bind;intro;apply pure;reflexivity.
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames);[apply kept|].
   apply CachedYields.bind;intro;apply pure;reflexivity.
Qed.
Theorem declaration mode fuel pins p d out:
 CachedInstallDriver.declStep(SourceRecordInstall.immediate mode fuel pins)p d=inr out->
 SourceSkelPush.skels(CachedInstallDriver.environment out)=declCSkels d(SourceSkelPush.skels(CachedInstallDriver.environment p)).
Proof.
 unfold CachedInstallDriver.declStep;destruct(SourcePins.andPinOk d);[|discriminate].
 destruct(CachedInstallDriver.step(SourceRecordInstall.immediate mode fuel pins)(CachedInstallDriver.position p)
 (CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)d empty)as[e|[[fe pend]post]]eqn:Run;[discriminate|].
 intro H;inversion H;subst out;exact(step mode fuel pins(CachedInstallDriver.position p)(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)d empty(fe,pend)post Run).
Qed.
Theorem install ds mode fuel pins:forall p out,
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds p=inr out->
 SourceSkelPush.skels(CachedInstallDriver.environment out)=
 fold_left(fun sk d=>declCSkels d sk)ds(SourceSkelPush.skels(CachedInstallDriver.environment p)).
Proof.
 induction ds;intros p out Run;cbn[CachedInstallDriver.install]in Run.
 - inversion Run;reflexivity.
 - destruct(CachedInstallDriver.declStep(SourceRecordInstall.immediate mode fuel pins)p a)as[e|next]eqn:First;[discriminate|].
   rewrite(IHds next out Run),(declaration mode fuel pins p a next First);reflexivity.
Qed.
Theorem accepted mode fuel pins ds env:
 CachedInstallDriver.checkDecls(SourceRecordInstall.immediate mode fuel pins)mode ds=inr env->envSkels env=streamSkels ds.
Proof.
 unfold CachedInstallDriver.checkDecls.
 destruct(CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds CachedInstallDriver.initial)as[e|p]eqn:Run;[discriminate|].
 destruct(CachedPending.walk mode(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p))as[e|[]];[discriminate|].
 intro H;inversion H;subst env;exact(install ds mode fuel pins CachedInstallDriver.initial p Run).
Qed.
Theorem modes modeA modeB fuelA fuelB pins ds envA envB:
 CachedInstallDriver.checkDecls(SourceRecordInstall.immediate modeA fuelA pins)modeA ds=inr envA->
 CachedInstallDriver.checkDecls(SourceRecordInstall.immediate modeB fuelB pins)modeB ds=inr envB->envSkels envA=envSkels envB.
Proof. intros A B;rewrite(accepted modeA fuelA pins ds envA A),(accepted modeB fuelB pins ds envB B);reflexivity. Qed.
End CachedSkelDriver.
Print Assumptions CachedSkelDriver.accepted.
Print Assumptions CachedSkelDriver.modes.
