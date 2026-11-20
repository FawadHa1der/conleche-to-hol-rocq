(** Actual predictions and accepted serial prefixes imply the source
    publication guard for a worker result stored at its own record slot. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CachedState CachedInstallDriver SourceRecordInstall
 SourceDeferredBase SourceDeferredSlots SourceInstallSkel SourceSkelCounters SourceWorkerResult
 SourceWorkerPrediction SourceWorkerTables SourcePredictionAssembly SourcePredictionCoverage
 SourcePredictionCounters SourcePredictionLookup SourcePredictionAcceptedLookup.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePublishedSlots.
Import BlockInstallation SourceDeferredBase SourceDeferredSlots.
Lemma slots_from_entries hash B slots Q L:forall v,
 (forall j ci,nth_error L j=Some ci->exists k j',
 baseGet hash B(ci_name ci)=Some(v+j,(k,j')) /\
 slotGet slots k j'=Some ci /\ slotTables slots k=Some Q)->
 slotsOk hash B slots Q v L=true.
Proof.
 induction L as[|ci L IH];intros v Entries;[reflexivity|].
 cbn[slotsOk];apply andb_true_iff;split.
 - destruct(Entries 0 ci eq_refl)as[k[j[Base[Slot Tables]]]].
   rewrite Nat.add_0_r in Base;unfold slotOk;rewrite Base,Nat.eqb_refl.
   apply andb_true_iff;split;[apply slot_is|apply slot_tables_is];assumption.
 - apply IH;intros j x At;destruct(Entries(S j)x At)as[k[l[Base[Slot Tables]]]].
   exists k,l;split;[replace(S v+j)with(v+S j)by lia;exact Base|auto].
Qed.
Lemma counter before d after hash parts:0<parts->
 nth_error(SourcePredictionAssembly.visibility(SourcePredictionAssembly.assemble
 (SourcePredictionCoverage.predictions(before++d::after)hash parts)))(length before)=
 Some(SourceSkelCounters.predictedEnd before 0).
Proof.
 intro Parts;rewrite SourcePredictionCounters.counter_at by(auto;rewrite length_app;cbn[length];lia).
 rewrite firstn_app,firstn_all,Nat.sub_diag;cbn[firstn];rewrite app_nil_r;reflexivity.
Qed.
Theorem published mode fuel pins missing before d after out hash parts slots L Q vg:
 0<parts->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)(before++[d])CachedInstallDriver.initial=inr out->
 SourceWorkerResult.workerRes mode fuel pins missing(before++d::after)hash
 (SourcePredictionLookup.actual(before++d::after)hash parts)slots
 (SourcePredictionAssembly.visibility(SourcePredictionAssembly.assemble
 (SourcePredictionCoverage.predictions(before++d::after)hash parts)))(length before)=ret(L,Q,vg)->
 nth_error slots(length before)=Some(L,Q)->
 commitOk hash(SourcePredictionLookup.actual(before++d::after)hash parts)slots
 (SourceSkelCounters.predictedEnd before 0)L Q=true.
Proof.
 intros Parts Accepted Run Published.
 assert(Decl:nth_error(before++d::after)(length before)=Some d).
 {rewrite nth_error_app2 by lia;rewrite Nat.sub_diag;reflexivity. }
 pose proof(counter before d after hash parts Parts)as Counter.
 destruct(SourceWorkerPrediction.worker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Decl Counter Run)as[Names Count].
 pose proof(SourceWorkerTables.worker _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Decl Counter Run)as Owned.
 unfold commitOk;apply andb_true_iff;split.
 - apply slots_from_entries;intros j ci At;exists(length before),j;split.
   + eapply SourcePredictionAcceptedLookup.record;[exact Parts|exact Accepted|].
     rewrite<-Names,nth_error_map,At;reflexivity.
   + unfold slotGet,slotTables;rewrite Published;cbn;auto.
 - apply forallb_forall;intros t Member.
   destruct(in_map_iff ci_name L(pt_structName t))as[Forward Backward].
   destruct(Forward(Owned t Member))as[ci[Name InCi]].
   apply existsb_exists;exists ci;split;[exact InCi|apply Name_eqb_eq;exact Name].
Qed.
End SourcePublishedSlots.
Print Assumptions SourcePublishedSlots.published.
