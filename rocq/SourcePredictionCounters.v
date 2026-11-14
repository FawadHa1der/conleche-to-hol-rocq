(** Actual assembled counters at every record equal the exact serial
    prefix's resulting visibility, using the proved all-record skeleton. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceInstallSkel SourceSkelCounters
 SourcePredictionAssembly SourcePredictionCoverage SourceRecordInstall CachedInstallDriver.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionCounters.
Import SourcePredictionAssembly SourcePredictionCoverage.
Lemma prefix_at ns:forall start k,k<length ns->
 nth_error(prefixes ns start)k=Some(start+total(firstn k ns)).
Proof.
 induction ns as[|n ns IH];intros start[|k]Inside;cbn[length]in Inside;try lia.
 - cbn[prefixes nth_error firstn total];rewrite Nat.add_0_r;reflexivity.
 - cbn[prefixes nth_error firstn];rewrite IH by lia;unfold total;cbn[fold_right];rewrite Nat.add_assoc;reflexivity.
Qed.
Lemma end_spec ds:forall start,SourceSkelCounters.predictedEnd ds start=
 start+total(map(fun d=>length(SourceInstallSkel.predictSlots d))ds).
Proof.
 induction ds as[|d ds IH];intro start.
 - change(start=start+0);lia.
 - change(SourceSkelCounters.predictedEnd ds(start+length(SourceInstallSkel.predictSlots d))=
   start+total(map(fun d=>length(SourceInstallSkel.predictSlots d))(d::ds))).
   rewrite IH;unfold total;cbn[map fold_right];lia.
Qed.
Theorem counter_at ds hash parts k:0<parts->k<length ds->
 nth_error(visibility(assemble(predictions ds hash parts)))k=
 Some(SourceSkelCounters.predictedEnd(firstn k ds)0).
Proof.
 intros Parts Inside;rewrite(counters ds hash parts Parts),prefix_at by(rewrite length_map;exact Inside).
 rewrite firstn_map,end_spec;reflexivity.
Qed.
Theorem serial mode fuel pins ds hash parts k out:0<parts->k<length ds->
 CachedInstallDriver.install(SourceRecordInstall.immediate mode fuel pins)(firstn k ds)CachedInstallDriver.initial=inr out->
 nth_error(visibility(assemble(predictions ds hash parts)))k=
 Some(SourceIndex.visibleBelow(CachedInstallDriver.environment out)).
Proof.
 intros Parts Inside Run;rewrite(counter_at ds hash parts k Parts Inside).
 destruct(SourceSkelCounters.install(firstn k ds)mode fuel pins CachedInstallDriver.initial out SourceIndexBelow.initial Run)as[_ Counter].
 rewrite Counter;reflexivity.
Qed.
End SourcePredictionCounters.
Print Assumptions SourcePredictionCounters.serial.
