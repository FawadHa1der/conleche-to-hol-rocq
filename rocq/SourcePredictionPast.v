(** Every visible actual frozen-base entry belongs to a strictly earlier
    record, including duplicate names and zero-size prediction records. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceInstallSkel SourcePredictChunk
 SourcePredictionAssembly SourcePredictionLookup SourcePredictionEntries SourcePredictionCounters
 SourcePredictionFirstPosition SourceSkelCounters.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionPast.
Import SourcePredictionLookup SourcePredictionEntries SourcePredictionFirstPosition.
Lemma lookup_member ss:forall n off c pos,lookup n off ss=Some(c,pos)->off<=c /\ In(n,pos)ss.
Proof.
 induction ss as[|[key value]ss IH];intros n off c pos Hit;[discriminate|].
 cbn[lookup]in Hit;destruct(Name_eqb key n)eqn:Name.
 - apply Name_eqb_eq in Name;inversion Hit;subst;split;[lia|left;reflexivity].
 - destruct(IH n(S off)c pos Hit)as[Bound Member];split;[lia|right;exact Member].
Qed.
Lemma indexed_record ns:forall start j n k l,
 In(n,(k,l))(SourcePredictChunk.indexed start j ns)->k=start.
Proof.
 induction ns;intros start j n k l Member;[contradiction|].
 cbn[SourcePredictChunk.indexed In]in Member;destruct Member as[Equal|Member].
 - inversion Equal;reflexivity.
 - exact(IHns start(S j)n k l Member).
Qed.
Lemma record_member ds:forall start n k j,In(n,(k,j))(recordSlots ds start)->start<=k<start+length ds.
Proof.
 induction ds as[|d ds IH];intros start n k j Member;[contradiction|].
 cbn[recordSlots]in Member;apply in_app_iff in Member as[Here|Later].
 - pose proof(indexed_record(SourceInstallSkel.predictSlots d)start 0 n k j Here);cbn[length];lia.
 - pose proof(IH(S start)n k j Later);cbn[length];lia.
Qed.
Lemma record_length ds:forall start,length(recordSlots ds start)=
 SourcePredictionAssembly.total(map(fun d=>length(SourceInstallSkel.predictSlots d))ds).
Proof.
 induction ds;intro start;[reflexivity|].
 cbn[recordSlots];rewrite length_app,SourcePredictChunk.indexed_length,IHds;reflexivity.
Qed.
Theorem visible before after hash parts n c k j:0<parts->
 SourceDeferredBase.baseGet hash(SourcePredictionLookup.actual(before++after)hash parts)n=Some(c,(k,j))->
 c<SourceSkelCounters.predictedEnd before 0->k<length before.
Proof.
 intros Parts Hit Inside;rewrite(actual_lookup _ _ _ Parts),(SourcePredictionEntries.actual _ _ _ Parts),
 record_append,lookup_append in Hit.
 destruct(lookup n 0(recordSlots before 0))as[[counter pos]|]eqn:Earlier.
 - inversion Hit;subst counter pos.
   destruct(lookup_member _ _ _ _ _ Earlier)as[_ Member].
   pose proof(record_member before 0 n k j Member);lia.
 - destruct(lookup_member _ _ _ _ _ Hit)as[Bound _].
   rewrite record_length in Bound;rewrite SourcePredictionCounters.end_spec in Inside;lia.
Qed.
Theorem at_record ds hash parts r n c k j:0<parts->
 SourceDeferredBase.baseGet hash(SourcePredictionLookup.actual ds hash parts)n=Some(c,(k,j))->
 c<SourceSkelCounters.predictedEnd(firstn r ds)0->k<r.
Proof.
 intros Parts Hit Inside.
 assert(Split:ds=firstn r ds++skipn r ds)by(apply eq_sym,firstn_skipn).
 rewrite Split in Hit.
 pose proof(visible(firstn r ds)(skipn r ds)hash parts n c k j Parts Hit Inside)as Bound.
 rewrite length_firstn in Bound;lia.
Qed.
End SourcePredictionPast.
Print Assumptions SourcePredictionPast.at_record.
