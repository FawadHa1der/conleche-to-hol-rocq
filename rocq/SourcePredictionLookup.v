(** The fully computed prediction/base pipeline returns the first global
    occurrence of a name, with its exact counter, record and position. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceBaseInsert SourceBaseBuilder SourceBaseFirst SourceBuiltFirst
 SourcePredictChunk SourcePredictBuckets SourcePredictionAssembly SourcePredictionCoverage SourceBucketOffsets.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionLookup.
Import SourcePredictChunk SourcePredictBuckets SourcePredictionAssembly.
Fixpoint lookup n off(ss:SourceBaseInsert.PredictedSlots):option SourceDeferredBase.Entry:=match ss with
|[]=>None|(key,pos)::rest=>if Name_eqb key n then Some(off,pos)else lookup n(S off)rest end.
Lemma selected hash parts ss:forall whole off n s,
 (forall j,nth_error whole(off+j)=nth_error ss j)->SourceDeferredBase.shard hash n parts=s->
 SourceBaseFirst.first whole 0(matching hash parts s off ss)n=lookup n off ss.
Proof.
 induction ss as[|[key pos]ss IH];intros whole off n s Reads Shard;[reflexivity|].
 assert(Head:nth_error whole off=Some(key,pos))by(rewrite<-(Nat.add_0_r off),Reads;reflexivity).
 assert(Tail:forall j,nth_error whole(S off+j)=nth_error ss j).
 {intro j;replace(S off+j)with(off+S j)by lia;rewrite Reads;reflexivity. }
 cbn[matching lookup];destruct(Name_eqb key n)eqn:Name.
 - apply Name_eqb_eq in Name;subst key;rewrite Shard,Nat.eqb_refl.
   cbn[SourceBaseFirst.first];unfold SourceBaseFirst.candidate;cbn[Nat.add];rewrite Head,Name_eqb_refl;reflexivity.
 - destruct(SourceDeferredBase.shard hash key parts=?s).
   + cbn[SourceBaseFirst.first];unfold SourceBaseFirst.candidate;cbn[Nat.add];rewrite Head,Name;apply IH;assumption.
   + apply IH;assumption.
Qed.
Lemma sequence_at count:forall start k,k<count->nth_error(seq start count)k=Some(start+k).
Proof.
 induction count;intros start[|k]Inside;try lia;cbn[seq nth_error].
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IHcount by lia;f_equal;lia.
Qed.
Definition base ps parts:=map(SourceBaseBuilder.buildShard(globalSlots(assemble ps))(offsets(assemble ps))(map buckets ps))(seq 0 parts).
Theorem first_global hash parts ps:0<parts->Forall(Correct hash parts)ps->forall n,
 SourceDeferredBase.baseGet hash(base ps parts)n=lookup n 0(globalSlots(assemble ps)).
Proof.
 intros Parts All n;unfold SourceDeferredBase.baseGet,base;rewrite length_map,length_seq.
 assert(Inside:SourceDeferredBase.shard hash n parts<parts).
 {unfold SourceDeferredBase.shard;apply Nat.mod_upper_bound;lia. }
 rewrite nth_error_map,(sequence_at parts 0(SourceDeferredBase.shard hash n parts)Inside).
 cbn[option_map Nat.add];rewrite SourceBuiltFirst.shard,length_map.
 rewrite(SourceBucketOffsets.counters_correct hash parts ps All(SourceDeferredBase.shard hash n parts)Inside).
 apply selected;[intro;reflexivity|reflexivity].
Qed.
Definition actual ds hash parts:=base(SourcePredictionCoverage.predictions ds hash parts)parts.
Theorem actual_lookup ds hash parts:0<parts->forall n,
 SourceDeferredBase.baseGet hash(actual ds hash parts)n=
 lookup n 0(globalSlots(assemble(SourcePredictionCoverage.predictions ds hash parts))).
Proof.
 intro Parts;unfold actual;apply first_global;[exact Parts|].
 unfold SourcePredictionCoverage.predictions;apply Forall_forall;intros p Member.
 apply in_map_iff in Member as[pair[<- _]];apply SourcePredictBuckets.chunk.
Qed.
End SourcePredictionLookup.
Print Assumptions SourcePredictionLookup.first_global.
Print Assumptions SourcePredictionLookup.actual_lookup.
