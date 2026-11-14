(** Chunk-relative prediction buckets become exactly the corresponding
    absolute global counters when the actual assembly offsets are used. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceBaseBuilder SourceBuiltFirst SourcePredictChunk SourcePredictBuckets
 SourcePredictionAssembly SourcePredictionCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBucketOffsets.
Import SourcePredictChunk SourcePredictBuckets SourcePredictionAssembly.
Lemma offsets_fold ps:forall a,
 offsets(fold_left addChunk ps a)=offsets a++prefixes(map(fun p=>length(slots p))ps)(length(globalSlots a)).
Proof.
 induction ps as[|p ps IH];intro a.
 - cbn[fold_left map prefixes];rewrite app_nil_r;reflexivity.
 - cbn[fold_left];rewrite IH;cbn[addChunk offsets globalSlots map prefixes];rewrite length_app,<-app_assoc;reflexivity.
Qed.
Lemma matching_shift hash parts s ss:forall shift start,
 matching hash parts s(shift+start)ss=map(fun i=>shift+i)(matching hash parts s start ss).
Proof.
 induction ss as[|[n pos]ss IH];intros shift start;[reflexivity|].
 cbn[matching];replace(S(shift+start))with(shift+S start)by lia.
 rewrite IH;destruct(SourceDeferredBase.SourceDeferredBase.shard hash n parts=?s);reflexivity.
Qed.
Fixpoint flattened s ps start:=match ps with[]=>[]|p::rest=>
 map(fun i=>start+i)(nth s(buckets p)[])++flattened s rest(start+length(slots p))end.
Lemma enumerated ps:forall start s,
 SourceBuiltFirst.counters(prefixes(map(fun p=>length(slots p))ps)start)(map buckets ps)s(seq 0(length ps))=
 flattened s ps start.
Proof.
 induction ps as[|p ps IH];intros start s;[reflexivity|].
 cbn[length seq map prefixes flattened SourceBuiltFirst.counters SourceBaseBuilder.bucket nth_error nth concat].
 rewrite SourcePredictionCoverage.sequence_succ,map_map.
 change(map(fun i=>start+i)(nth s(buckets p)[])++
  SourceBuiltFirst.counters(prefixes(map(fun p=>length(slots p))ps)(start+length(slots p)))(map buckets ps)s(seq 0(length ps))=
  map(fun i=>start+i)(nth s(buckets p)[])++flattened s ps(start+length(slots p))).
 rewrite IH;reflexivity.
Qed.
Theorem flattened_correct hash parts ps:Forall(Correct hash parts)ps->forall start s,s<parts->
 flattened s ps start=matching hash parts s start(concat(map slots ps)).
Proof.
 intro All;induction All as[|p ps[Length At]All IH];intros start s Inside;[reflexivity|].
 cbn[flattened map concat];rewrite matching_append,IH by exact Inside.
 pose proof(nth_error_nth(buckets p)s[](At s Inside))as Bucket.
 rewrite Bucket,<-(matching_shift hash parts s(slots p)start 0),Nat.add_0_r;reflexivity.
Qed.
Theorem counters_correct hash parts ps:Forall(Correct hash parts)ps->forall s,s<parts->
 SourceBuiltFirst.counters(offsets(assemble ps))(map buckets ps)s(seq 0(length ps))=
 matching hash parts s 0(globalSlots(assemble ps)).
Proof.
 intros All s Inside;unfold assemble;rewrite offsets_fold,slots_fold;cbn[offsets globalSlots length app].
 rewrite enumerated;apply flattened_correct;assumption.
Qed.
End SourceBucketOffsets.
Print Assumptions SourceBucketOffsets.counters_correct.
