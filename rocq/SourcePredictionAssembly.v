(** The exact post-prediction prefix sums in parInstall: each chunk starts
    at the current concatenated slot count. Correct chunk sizes suffice. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceBaseInsert SourcePredictChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionAssembly.
Import SourcePredictChunk.
Definition total:=fold_right Nat.add 0.
Fixpoint prefixes sizes start:=match sizes with[]=>[]|n::rest=>start::prefixes rest(start+n)end.
Lemma prefixes_length ns:forall start,length(prefixes ns start)=length ns.
Proof. induction ns;intro;[reflexivity|cbn[prefixes length];rewrite IHns;reflexivity]. Qed.
Lemma prefixes_append xs:forall ys start,
 prefixes(xs++ys)start=prefixes xs start++prefixes ys(start+total xs).
Proof.
 induction xs;intros;cbn[prefixes app total];[rewrite Nat.add_0_r;reflexivity|].
 rewrite IHxs;unfold total;cbn[fold_right];rewrite Nat.add_assoc;reflexivity.
Qed.
Definition Consistent p:=length(slots p)=total(sizes p).
Lemma indexed_total ds ks:
 length(concat(map(fun k=>indexed k 0(namesAt ds k))ks))=total(map(fun k=>length(namesAt ds k))ks).
Proof.
 induction ks;[reflexivity|cbn[concat map total];rewrite length_app,indexed_length,IHks;reflexivity].
Qed.
Theorem chunk ds hash nshards lo hi:Consistent(predictChunk ds hash nshards lo hi).
Proof.
 unfold Consistent,predictChunk;rewrite sizes_spec,slots_spec;cbn[sizes slots app];apply indexed_total.
Qed.
Record Assembly:=mkAssembly{visibility:list nat;offsets:list nat;globalSlots:SourceBaseInsert.PredictedSlots}.
Definition addChunk a p:=mkAssembly(visibility a++prefixes(sizes p)(length(globalSlots a)))
 (offsets a++[length(globalSlots a)])(globalSlots a++slots p).
Definition assemble ps:=fold_left addChunk ps(mkAssembly[][][]).
Theorem slots_fold ps:forall a,
 globalSlots(fold_left addChunk ps a)=globalSlots a++concat(map slots ps).
Proof.
 induction ps as[|p ps IHps];intro a;[cbn[fold_left map concat];rewrite app_nil_r;reflexivity|].
 cbn[fold_left];rewrite IHps;cbn[addChunk globalSlots map concat];rewrite app_assoc;reflexivity.
Qed.
Theorem visibility_fold ps:Forall Consistent ps->forall a,
 visibility(fold_left addChunk ps a)=visibility a++prefixes(concat(map sizes ps))(length(globalSlots a)).
Proof.
 intro All;induction All as[|p ps Count All IH];intro a.
 - cbn[fold_left map concat prefixes];rewrite app_nil_r;reflexivity.
 - cbn[fold_left];rewrite IH;cbn[addChunk visibility globalSlots map concat].
   rewrite length_app,Count,prefixes_append,app_assoc;reflexivity.
Qed.
Theorem assembled ps:Forall Consistent ps->
 visibility(assemble ps)=prefixes(concat(map sizes ps))0 /\globalSlots(assemble ps)=concat(map slots ps).
Proof. intro All;unfold assemble;rewrite(visibility_fold ps All),slots_fold;split;reflexivity. Qed.
End SourcePredictionAssembly.
Print Assumptions SourcePredictionAssembly.chunk.
Print Assumptions SourcePredictionAssembly.assembled.
