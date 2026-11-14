(** Every accepting serial step advances by its declaration's predicted
    slot count. This includes tables and arbitrary bounded worker views. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CoreNative SourceTrustStage SourcePins SourceIndex SourceIndexBelow
 SourceIndexDelta SourceIndexTwin SourceDeltaEffects SourcePushedFrom SourceInstallSkel SourceSkelPush SourceSkelAppend
 CachedState CachedYields CachedRelRun CachedTwinImmediate CachedInstallDriver SourceRecordInstall CachedSkelDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSkelCounters.
Import BlockInstallation CachedState CachedYields SourceInstallSkel.
Definition Delta fe next:=exists L Q,next=SourceIndexDelta.pushDelta L Q fe.
Lemma immediate mode fuel pins fe d:SourceIndexBelow.Below fe->
 Yields(SourceRecordInstall.immediate mode fuel pins fe d)(Delta fe).
Proof.
 intros Below s next post Run;unfold SourceRecordInstall.immediate in Run.
 assert(Twin:SourceIndexTwin.Twin fe fe)by(constructor;try reflexivity;exact Below).
 destruct(CachedTwinImmediate.step mode fuel pins fe fe d Twin s)as[[e[Bad _]]|[a[b[out[A[B Pushed]]]]]].
 - rewrite Run in Bad;discriminate.
 - rewrite Run in A;injection A;intros;subst a out.
   destruct Pushed as[L[Q[Push _]]];exists L,Q;exact Push.
Qed.
Lemma single fe ci:Delta fe(SourceIndex.push fe ci).
Proof. exists[ci],[];reflexivity. Qed.
Lemma kept mode fuel pins fe pend d:SourceIndexBelow.Below fe->
 Yields(CachedInstallDriver.keep(SourceRecordInstall.immediate mode fuel pins)fe pend d)(fun q=>Delta fe(fst q)).
Proof.
 intro Below;unfold CachedInstallDriver.keep;eapply bind_using;[apply immediate;exact Below|intros next Push].
 apply pure;exact Push.
Qed.
Theorem step mode fuel pins i fe pend d:SourceIndexBelow.Below fe->
 Yields(CachedInstallDriver.step(SourceRecordInstall.immediate mode fuel pins)i fe pend d)(fun q=>Delta fe(fst q)).
Proof.
 intro Below;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|kind cv];
 cbn[CachedInstallDriver.step];try(apply kept;exact Below).
 - destruct(Name_mem(cv_name cv)CoreNative.CoreNative.natOpNames||Name_mem(cv_name cv)CoreNative.CoreNative.natDivModNames);[apply kept;exact Below|].
   apply CachedYields.bind;intro;apply pure;apply single.
 - apply CachedYields.bind;intro;apply CachedYields.bind;intro;apply pure;apply single.
 - destruct(Name_mem(cv_name cv)SourceTrustStage.reduceOpNames);[apply kept;exact Below|].
   apply CachedYields.bind;intro;apply pure;apply single.
Qed.
Theorem delta_count d fe next:Delta fe next->SourceSkelPush.skels next=declCSkels d(SourceSkelPush.skels fe)->
 SourceIndex.visibleBelow next=SourceIndex.visibleBelow fe+length(predictSlots d).
Proof.
 intros[L[Q ->]] Skels;rewrite SourceIndexDelta.delta_counter.
 apply(f_equal(@length InstallSkel))in Skels.
 unfold SourceSkelPush.skels,envSkels in Skels;rewrite SourceDeltaEffects.delta in Skels;cbn[env_consts]in Skels.
 rewrite SourceSkelAppend.delta in Skels;repeat first[rewrite length_app in Skels|rewrite length_map in Skels|rewrite length_rev in Skels].
 unfold predictSlots;rewrite length_rev,length_map;lia.
Qed.
Theorem declaration mode fuel pins p d out:
 SourceIndexBelow.Below(CachedInstallDriver.environment p)->
 CachedInstallDriver.declStep(SourceRecordInstall.immediate mode fuel pins)p d=inr out->
 SourceIndexBelow.Below(CachedInstallDriver.environment out) /\
 SourceIndex.visibleBelow(CachedInstallDriver.environment out)=
 SourceIndex.visibleBelow(CachedInstallDriver.environment p)+length(predictSlots d).
Proof.
 intros Below Run;pose proof(CachedSkelDriver.declaration mode fuel pins p d out Run)as Skels.
 assert(Push:Delta(CachedInstallDriver.environment p)(CachedInstallDriver.environment out)).
 {unfold CachedInstallDriver.declStep in Run;destruct(SourcePins.andPinOk d);[|discriminate].
  destruct(CachedInstallDriver.step(SourceRecordInstall.immediate mode fuel pins)(CachedInstallDriver.position p)
   (CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)d empty)as[e|[[fe pend]post]]eqn:Step;[discriminate|].
  inversion Run;subst out;exact(step mode fuel pins(CachedInstallDriver.position p)(CachedInstallDriver.environment p)
   (CachedInstallDriver.pendingChecks p)d Below empty(fe,pend)post Step). }
 split.
 - destruct Push as[L[Q ->]];apply SourceIndexDelta.delta_below;exact Below.
 - apply delta_count;assumption.
Qed.
Definition predictedEnd ds start:=fold_left(fun c d=>c+length(predictSlots d))ds start.
Theorem install ds mode fuel pins:forall p out,
 SourceIndexBelow.Below(CachedInstallDriver.environment p)->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)ds p=inr out->
 SourceIndexBelow.Below(CachedInstallDriver.environment out) /\
 SourceIndex.visibleBelow(CachedInstallDriver.environment out)=predictedEnd ds(SourceIndex.visibleBelow(CachedInstallDriver.environment p)).
Proof.
 induction ds;intros p out Below Run;cbn[CachedInstallDriver.install]in Run.
 - inversion Run;subst out;split;[exact Below|reflexivity].
 - destruct(CachedInstallDriver.declStep(SourceRecordInstall.immediate mode fuel pins)p a)as[e|next]eqn:Step;[discriminate|].
   destruct(declaration mode fuel pins p a next Below Step)as[Next Count].
   destruct(IHds next out Next Run)as[Last Result];split;[exact Last|rewrite Result,Count;reflexivity].
Qed.
End SourceSkelCounters.
Print Assumptions SourceSkelCounters.declaration.
Print Assumptions SourceSkelCounters.install.
