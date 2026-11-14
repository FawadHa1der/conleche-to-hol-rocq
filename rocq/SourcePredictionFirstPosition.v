(** First-occurrence lookup at a distinct accepted prefix is unaffected
    by any later prediction, including later duplicate names. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePredictionLookup SourcePredictionEntries SourcePredictionOrder SourcePredictChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionFirstPosition.
Import SourcePredictionLookup SourcePredictionEntries.
Lemma lookup_append xs:forall ys n start,lookup n start(xs++ys)=
 match lookup n start xs with Some entry=>Some entry|None=>lookup n(start+length xs)ys end.
Proof.
 induction xs as[|[key pos]xs IH];intros;cbn[lookup app length];[rewrite Nat.add_0_r;reflexivity|].
 rewrite IH;replace(S start+length xs)with(start+S(length xs))by lia;destruct(Name_eqb key n);reflexivity.
Qed.
Theorem distinct ss:NoDup(map fst ss)->forall start i n pos,nth_error ss i=Some(n,pos)->
 lookup n start ss=Some(start+i,pos).
Proof.
 induction ss as[|[key value]ss IH];intros Unique start[|i]n pos Entry;try discriminate.
 - cbn[nth_error]in Entry;injection Entry;intros;subst key value;cbn[lookup];rewrite Name_eqb_refl,Nat.add_0_r;reflexivity.
 - inversion Unique as[|x xs Fresh Rest];subst;cbn[nth_error]in Entry.
   assert(Different:Name_eqb key n=false).
   {destruct(Name_eqb key n)eqn:Name;[|reflexivity];apply Name_eqb_eq in Name;subst key;exfalso;apply Fresh.
    apply in_map_iff;exists(n,pos);split;[reflexivity|eapply nth_error_In;exact Entry]. }
   cbn[lookup];rewrite Different,(IH Rest(S start)i n pos Entry);f_equal;f_equal;lia.
Qed.
Theorem record_append xs:forall ys start,recordSlots(xs++ys)start=
 recordSlots xs start++recordSlots ys(start+length xs).
Proof.
 induction xs;intros;cbn[recordSlots app length];[rewrite Nat.add_0_r;reflexivity|].
 rewrite IHxs;replace(S start+length xs)with(start+S(length xs))by lia;rewrite app_assoc;reflexivity.
Qed.
Theorem record_names ds:forall start,map fst(recordSlots ds start)=SourcePredictionOrder.ordered ds.
Proof.
 induction ds;intro start;[reflexivity|cbn[recordSlots];rewrite map_app,SourcePredictionOrder.indexed_names,IHds;reflexivity].
Qed.
End SourcePredictionFirstPosition.
Print Assumptions SourcePredictionFirstPosition.distinct.
Print Assumptions SourcePredictionFirstPosition.record_names.
