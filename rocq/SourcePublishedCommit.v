(** The check made after publishing an actual worker result is exactly
    the declaration pin. Its successful slot conjunct is derived from
    serial-prefix agreement and the actual prediction pipeline. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CachedInstallDriver SourceRecordInstall SourceRecordCommit
 SourceIndex SourceIndexBelow SourceDeferredView SourcePins SourceSkelCounters SourceWorkerResult
 SourcePredictionAssembly SourcePredictionCoverage SourcePredictionLookup SourcePublishedSlots.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePublishedCommit.
Import BlockInstallation CachedInstallDriver.
Definition counters ds hash parts:=SourcePredictionAssembly.visibility(SourcePredictionAssembly.assemble
 (SourcePredictionCoverage.predictions ds hash parts)).
Lemma append immediate xs:forall ys p,
 install immediate(xs++ys)p=match install immediate xs p with inl e=>inl e|inr q=>install immediate ys q end.
Proof.
 induction xs as[|d xs IH];intros ys p;[reflexivity|].
 cbn[install app];destruct(declStep immediate p d);[reflexivity|apply IH].
Qed.
Theorem good mode fuel pins missing before d after p hash parts slots:
 0<parts->
 install(SourceRecordInstall.immediate mode fuel pins)before initial=inr p->
 SourceDeferredView.Agrees hash(SourcePredictionLookup.actual(before++d::after)hash parts)slots(environment p)->
 nth_error slots(length before)=Some(SourceWorkerResult.slotOfRes
 (SourceWorkerResult.workerRes mode fuel pins missing(before++d::after)hash
 (SourcePredictionLookup.actual(before++d::after)hash parts)slots(counters(before++d::after)hash parts)(length before)))->
 SourceWorkerResult.goodB(before++d::after)hash(SourcePredictionLookup.actual(before++d::after)hash parts)
 slots(counters(before++d::after)hash parts)(length before)
 (SourceWorkerResult.workerRes mode fuel pins missing(before++d::after)hash
 (SourcePredictionLookup.actual(before++d::after)hash parts)slots(counters(before++d::after)hash parts)(length before))=
 SourcePins.andPinOk d.
Proof.
 intros Parts Prefix Agree Published.
 assert(Decl:nth_error(before++d::after)(length before)=Some d).
 {rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. }
 pose proof(SourcePublishedSlots.counter before d after hash parts Parts)as Counter.
 fold(counters(before++d::after)hash parts)in Counter.
 unfold SourceWorkerResult.goodB;rewrite Decl,Counter.
 destruct(SourcePins.andPinOk d)eqn:Pin;[|reflexivity].
 destruct(SourceWorkerResult.workerRes mode fuel pins missing(before++d::after)hash
 (SourcePredictionLookup.actual(before++d::after)hash parts)slots(counters(before++d::after)hash parts)(length before))
 as[e|[[L Q]vg]]eqn:Worker;[reflexivity|].
 cbn[SourceWorkerResult.slotOfRes]in Published;cbn[andb].
 destruct(SourceSkelCounters.install before mode fuel pins initial p SourceIndexBelow.initial Prefix)as[Below Count].
 assert(Step:declStep(SourceRecordInstall.immediate mode fuel pins)p d=
 SourceRecordCommit.commit(position p)(environment p)(pendingChecks p)(ret(L,Q,vg))).
 {destruct p as[i fe pend];cbn[environment position pendingChecks]in *.
  rewrite(SourceRecordCommit.exact_step mode fuel pins hash(SourcePredictionLookup.actual(before++d::after)hash parts)
   slots fe i pend d Below Agree Pin).
  rewrite(SourceWorkerResult.at_record _ _ _ _ _ _ _ _ _ _ _ _ Decl Counter)in Worker.
  rewrite Count;exact(f_equal(SourceRecordCommit.commit i fe pend)Worker). }
 unfold SourceRecordCommit.commit in Step.
 eapply SourcePublishedSlots.published;[exact Parts| |exact Worker|exact Published].
 rewrite append,Prefix;cbn[install];rewrite Step;reflexivity.
Qed.
End SourcePublishedCommit.
Print Assumptions SourcePublishedCommit.good.
