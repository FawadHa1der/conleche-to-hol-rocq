(** Complete finite commit-loop behavior for actual predictions and
    workers whose published slots and ordered delivered indices agree.
    Those two observations are explicit native publication boundaries. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CachedInstallDriver SourceRecordInstall SourceRecordCommit
 SourceIndex SourceIndexBelow SourceIndexDelta SourceDeferredBase SourceDeferredView SourceBaseBuilder SourcePins
 SourceSkelCounters SourceWorkerResult SourceWorkerCommit SourceParallelCommit SourcePredictionLookup
 SourcePublishedSlots SourcePublishedCommit.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePublishedParallel.
Import BlockInstallation CachedInstallDriver SourceWorkerResult SourceParallelCommit.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)(missing:BlockError).
Variables(ds:list Declaration)(hash:Name->nat)(parts:nat)(slots:SourceDeferredBase.Slots)(replies:list(option nat)).
Hypothesis Parts:0<parts.
Let B:=SourcePredictionLookup.actual ds hash parts.
Let vis:=SourcePublishedCommit.counters ds hash parts.
Hypothesis Replies:forall k,k<length ds->nth_error replies k=Some(Some k).
Hypothesis Published:forall k,k<length ds->nth_error slots k=
 Some(slotOfRes(workerRes mode fuel pins missing ds hash B slots vis k)).
Lemma injective:SourceDeferredBase.BaseInj hash B.
Proof. unfold B,SourcePredictionLookup.actual,SourcePredictionLookup.base;apply SourceBaseBuilder.direct_base_injective. Qed.
Theorem matches rest:forall before p,ds=before++rest->
 install(SourceRecordInstall.immediate mode fuel pins)before initial=inr p->
 SourceDeferredView.Agrees hash B slots(environment p)->
 loop mode fuel pins missing ds hash B slots vis replies rest(length before)(CachedInstallDriver.position p)
 (SourceIndex.visibleBelow(environment p))(environment p)(pendingChecks p)=
 Verdict(install(SourceRecordInstall.immediate mode fuel pins)rest p).
Proof.
 induction rest as[|d rest IH];intros before p Ds Prefix Agree.
 - destruct p;reflexivity.
 - assert(Inside:length before<length ds)by(rewrite Ds,length_app;cbn[length];lia).
   assert(Decl:nth_error ds(length before)=Some d).
   {rewrite Ds,nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. }
   destruct(SourceSkelCounters.install before mode fuel pins initial p SourceIndexBelow.initial Prefix)as[Below Count].
   assert(Counter:nth_error vis(length before)=Some(SourceIndex.visibleBelow(environment p))).
   {rewrite Count;unfold vis;rewrite Ds;apply SourcePublishedSlots.counter;exact Parts. }
   assert(Good:goodB ds hash B slots vis(length before)
    (workerRes mode fuel pins missing ds hash B slots vis(length before))=SourcePins.andPinOk d).
   {pose proof(SourcePublishedCommit.good mode fuel pins missing before d rest p hash parts slots Parts Prefix)as G.
    rewrite<-Ds in G;apply G;[exact Agree|apply Published;exact Inside]. }
   cbn[loop];rewrite Counter,Nat.eqb_refl,(Replies(length before)Inside),Nat.eqb_refl,Good.
   destruct(SourcePins.andPinOk d)eqn:Pin.
   + assert(GoodTrue:goodB ds hash B slots vis(length before)
      (workerRes mode fuel pins missing ds hash B slots vis(length before))=true)by exact Good.
     pose proof(SourceWorkerCommit.exact_step mode fuel pins missing ds hash B slots vis(length before)d
      (environment p)(CachedInstallDriver.position p)(pendingChecks p)Decl Counter Below Agree GoodTrue)as Step.
     replace(mkAccumulator(CachedInstallDriver.position p)(environment p)(pendingChecks p))with p in Step by(destruct p;reflexivity).
     destruct(workerRes mode fuel pins missing ds hash B slots vis(length before))as[e|[[L Q]vg]]eqn:Worker.
     * cbn[install];rewrite Step;reflexivity.
     * rewrite<-Worker in GoodTrue.
       destruct(SourceWorkerCommit.accepted mode fuel pins missing ds hash B slots vis(length before)d
       (environment p)(CachedInstallDriver.position p)(pendingChecks p)L Q vg Decl Counter injective Below Agree GoodTrue Worker)
       as[Accepted[NextBelow NextAgree]].
       replace(mkAccumulator(CachedInstallDriver.position p)(environment p)(pendingChecks p))with p in Accepted by(destruct p;reflexivity).
       cbn[install];rewrite Accepted.
       set(next:=mkAccumulator(S(CachedInstallDriver.position p))(SourceIndexDelta.pushDelta L Q(environment p))
        (SourceRecordInstall.pushPending(pendingChecks p)(CachedInstallDriver.position p)(SourceIndex.visibleBelow(environment p))vg)).
       assert(PrefixNext:install(SourceRecordInstall.immediate mode fuel pins)(before++[d])initial=inr next).
       {rewrite SourcePublishedCommit.append,Prefix;cbn[install];rewrite Accepted;reflexivity. }
       specialize(IH(before++[d])next).
       assert(DsNext:ds=(before++[d])++rest)by(rewrite<-app_assoc;exact Ds).
       specialize(IH DsNext PrefixNext NextAgree).
       unfold next in IH;cbn[CachedInstallDriver.position environment pendingChecks]in IH.
       rewrite length_app in IH;cbn[length]in IH;rewrite Nat.add_1_r,SourceIndexDelta.delta_counter in IH;exact IH.
   + cbn[install].
     replace(mkAccumulator(CachedInstallDriver.position p)(environment p)(pendingChecks p))with p by(destruct p;reflexivity).
     rewrite(CachedInstallDriver.and_first _ p d Pin);reflexivity.
Qed.
Theorem run:SourceParallelCommit.run mode fuel pins missing ds hash B slots vis replies=
 Verdict(install(SourceRecordInstall.immediate mode fuel pins)ds initial).
Proof.
 exact(matches ds [] initial eq_refl eq_refl(SourceDeferredView.initial hash B slots)).
Qed.
End Program.
End SourcePublishedParallel.
Print Assumptions SourcePublishedParallel.run.
