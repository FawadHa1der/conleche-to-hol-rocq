(** Exact global counters of each record's predicted names, retaining the
    source record index and its within-record position. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceInstallSkel SourcePredictChunk SourcePredictionAssembly
 SourcePredictionCoverage SourcePredictionOrder SourcePredictionCounters.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionEntries.
Import SourceInstallSkel SourcePredictChunk SourcePredictionAssembly SourcePredictionCoverage.
Fixpoint recordSlots ds start:=match ds with[]=>[]|d::rest=>indexed start 0(predictSlots d)++recordSlots rest(S start)end.
Lemma array_slots ds:forall start,
 concat(map(fun k=>indexed(start+k)0(namesAt ds k))(seq 0(length ds)))=recordSlots ds start.
Proof.
 induction ds as[|d ds IH];intro start;[reflexivity|].
 cbn[length seq map concat namesAt nth_error recordSlots];rewrite Nat.add_0_r,sequence_succ,map_map.
 f_equal;rewrite<-IH;f_equal;apply map_ext;intro k.
 replace(start+S k)with(S start+k)by lia;reflexivity.
Qed.
Theorem actual ds hash parts:0<parts->globalSlots(assemble(predictions ds hash parts))=recordSlots ds 0.
Proof.
 intro Parts;rewrite(SourcePredictionOrder.slots_actual ds hash parts Parts).
 exact(array_slots ds 0).
Qed.
Lemma indexed_at k ns:forall start j,
 nth_error(indexed k start ns)j=option_map(fun n=>(n,(k,start+j)))(nth_error ns j).
Proof.
 induction ns;intros start[|j];cbn[indexed nth_error option_map];try reflexivity.
 - rewrite Nat.add_0_r;reflexivity.
 - rewrite IHns;replace(S start+j)with(start+S j)by lia;reflexivity.
Qed.
Theorem record_at ds:forall start k d j,
 nth_error ds k=Some d->j<length(predictSlots d)->
 nth_error(recordSlots ds start)(total(map(fun d=>length(predictSlots d))(firstn k ds))+j)=
 option_map(fun n=>(n,(start+k,j)))(nth_error(predictSlots d)j).
Proof.
 induction ds as[|head ds IH];intros start[|k]d j At Bound;try discriminate.
 - cbn[nth_error]in At;injection At;intro;subst d.
   cbn[recordSlots firstn map];change(nth_error(indexed start 0(predictSlots head)++recordSlots ds(S start))j=option_map(fun n=>(n,(start+0,j)))(nth_error(predictSlots head)j)).
   rewrite nth_error_app1 by(rewrite indexed_length;exact Bound).
   rewrite indexed_at,Nat.add_0_r;reflexivity.
 - cbn[nth_error]in At;cbn[recordSlots firstn map];unfold total;cbn[fold_right].
   rewrite nth_error_app2 by(rewrite indexed_length;lia).
   rewrite indexed_length;replace(length(predictSlots head)+fold_right Nat.add 0(map(fun d=>length(predictSlots d))(firstn k ds))+j-length(predictSlots head))
    with(total(map(fun d=>length(predictSlots d))(firstn k ds))+j)by(unfold total;lia).
   rewrite(IH(S start)k d j At Bound);replace(S start+k)with(start+S k)by lia;reflexivity.
Qed.
Theorem entry ds hash parts k d j n:0<parts->nth_error ds k=Some d->nth_error(predictSlots d)j=Some n->
 nth_error(globalSlots(assemble(predictions ds hash parts)))
 (SourceSkelCounters.SourceSkelCounters.predictedEnd(firstn k ds)0+j)=Some(n,(k,j)).
Proof.
 intros Parts At Name;rewrite(actual ds hash parts Parts),SourcePredictionCounters.end_spec.
 cbn[Nat.add];rewrite(record_at ds 0 k d j At).
 - rewrite Name;reflexivity.
 - apply nth_error_Some;rewrite Name;discriminate.
Qed.
End SourcePredictionEntries.
Print Assumptions SourcePredictionEntries.entry.
