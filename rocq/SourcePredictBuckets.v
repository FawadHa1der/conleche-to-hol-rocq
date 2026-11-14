(** Every actual prediction bucket contains exactly its matching slot
    counters, in order. Empty and out-of-range modifications are retained. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourcePredictChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictBuckets.
Import SourcePredictChunk.
Lemma modify_length A i(f:A->A)xs:length(modify i f xs)=length xs.
Proof. revert i;induction xs;intros[|i];cbn[modify length];try reflexivity;rewrite IHxs;reflexivity. Qed.
Lemma modify_at A(xs:list A):forall i f k,nth_error(modify i f xs)k=
 if k=?i then option_map f(nth_error xs k)else nth_error xs k.
Proof.
 induction xs as[|x xs IH];intros i f k.
 - destruct i,k;cbn[modify nth_error Nat.eqb option_map];try reflexivity;destruct(k=?i);reflexivity.
 - destruct i,k;cbn[modify nth_error Nat.eqb option_map];try reflexivity;apply IH.
Qed.
Fixpoint matching hash nshards bucket off(ss:list(Name*(nat*nat))):list nat:=match ss with
|[]=>[]|(n,_)::rest=>if SourceDeferredBase.shard hash n nshards=?bucket
 then off::matching hash nshards bucket(S off)rest else matching hash nshards bucket(S off)rest end.
Lemma matching_append hash nshards bucket xs:forall off ys,
 matching hash nshards bucket off(xs++ys)=matching hash nshards bucket off xs++matching hash nshards bucket(off+length xs)ys.
Proof.
 induction xs as[|[n pos]xs IH];intros off ys;cbn[matching app length].
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IH;replace(S off+length xs)with(off+S(length xs))by lia.
   destruct(SourceDeferredBase.shard hash n nshards=?bucket);reflexivity.
Qed.
Definition Correct hash nshards(p:Prediction):=
 length(buckets p)=nshards /\ forall s,s<nshards->
 nth_error(buckets p)s=Some(matching hash nshards s 0(slots p)).
Theorem push_correct hash nshards k j n p:Correct hash nshards p->Correct hash nshards(push hash nshards k j n p).
Proof.
 intros[Length At];split.
 - cbn[push buckets];rewrite modify_length;exact Length.
 - intros s Inside;cbn[push buckets slots];rewrite modify_at,(At s Inside),matching_append.
   cbn[matching length Nat.add];rewrite Nat.eqb_sym.
   destruct(SourceDeferredBase.shard hash n nshards=?s);cbn[option_map];[reflexivity|rewrite app_nil_r;reflexivity].
Qed.
Theorem names_correct hash nshards k ns:forall j p,Correct hash nshards p->Correct hash nshards(names hash nshards k j ns p).
Proof. induction ns;intros j p Before;[exact Before|cbn[names];apply IHns,push_correct;exact Before]. Qed.
Theorem record_correct ds hash nshards p k:Correct hash nshards p->Correct hash nshards(record ds hash nshards p k).
Proof. intro Before;unfold record;apply names_correct;exact Before. Qed.
Theorem records_correct ds hash nshards ks:forall p,Correct hash nshards p->Correct hash nshards(records ds hash nshards ks p).
Proof.
 induction ks;intros p Before;[exact Before|].
 change(Correct hash nshards(records ds hash nshards ks(record ds hash nshards p a))).
 apply IHks,record_correct;exact Before.
Qed.
Lemma repeat_at A(x:A)n:forall k,k<n->nth_error(repeat x n)k=Some x.
Proof. induction n;intros[|k]Inside;cbn[repeat nth_error];try lia;[reflexivity|apply IHn;lia]. Qed.
Theorem chunk ds hash nshards lo hi:Correct hash nshards(predictChunk ds hash nshards lo hi).
Proof.
 unfold predictChunk;apply records_correct;split;cbn[buckets slots matching].
 - apply repeat_length.
 - intros s Inside;apply repeat_at;exact Inside.
Qed.
End SourcePredictBuckets.
Print Assumptions SourcePredictBuckets.chunk.
