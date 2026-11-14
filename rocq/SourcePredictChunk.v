(** Exact finite value computation of Driver/ParInstall.predictChunk.
    Hash observations are explicit, as in the existing frozen base model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceInstallSkel SourceDeferredBase SourceBaseInsert.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictChunk.
Record Prediction:=mkPrediction{
 sizes:list nat;slots:SourceBaseInsert.PredictedSlots;buckets:list(list nat)}.
Fixpoint modify {A}(i:nat)(f:A->A)(xs:list A):list A:=match i,xs with
|_,[]=>[]|0,x::rest=>f x::rest|S j,x::rest=>x::modify j f rest end.
Definition namesAt ds k:=match nth_error ds k with
|Some d=>SourceInstallSkel.predictSlots d|None=>[]end.
Definition push hash nshards k j n p:=mkPrediction(sizes p)(slots p++[(n,(k,j))])
 (modify(SourceDeferredBase.shard hash n nshards)(fun xs=>xs++[length(slots p)])(buckets p)).
Fixpoint names hash nshards k j ns p:=match ns with
|[]=>p|n::rest=>names hash nshards k(S j)rest(push hash nshards k j n p)end.
Definition record ds hash nshards p k:=let ns:=namesAt ds k in
 names hash nshards k 0 ns(mkPrediction(sizes p++[length ns])(slots p)(buckets p)).
Definition records ds hash nshards ks p:=fold_left(record ds hash nshards)ks p.
Definition predictChunk ds hash nshards lo hi:=records ds hash nshards(seq lo(hi-lo))
 (mkPrediction[][](repeat[]nshards)).
Fixpoint indexed(k j:nat)(ns:list Name):=match ns with[]=>[]|n::rest=>(n,(k,j))::indexed k(S j)rest end.
Lemma indexed_length k ns:forall j,length(indexed k j ns)=length ns.
Proof. induction ns;intro j;[reflexivity|cbn[indexed length];rewrite IHns;reflexivity]. Qed.
Lemma names_sizes hash nshards k ns:forall j p,sizes(names hash nshards k j ns p)=sizes p.
Proof. induction ns;intros;[reflexivity|cbn[names];rewrite IHns;reflexivity]. Qed.
Lemma names_slots hash nshards k ns:forall j p,slots(names hash nshards k j ns p)=slots p++indexed k j ns.
Proof.
 induction ns;intros;[cbn[names indexed];rewrite app_nil_r;reflexivity|].
 cbn[names indexed];rewrite IHns;cbn[push slots];rewrite<-app_assoc;reflexivity.
Qed.
Lemma record_sizes ds hash nshards p k:sizes(record ds hash nshards p k)=sizes p++[length(namesAt ds k)].
Proof. unfold record;rewrite names_sizes;reflexivity. Qed.
Lemma record_slots ds hash nshards p k:slots(record ds hash nshards p k)=slots p++indexed k 0(namesAt ds k).
Proof. unfold record;rewrite names_slots;reflexivity. Qed.
Theorem sizes_spec ds hash nshards ks:forall p,
 sizes(records ds hash nshards ks p)=sizes p++map(fun k=>length(namesAt ds k))ks.
Proof.
 induction ks;intro p;[cbn[records fold_left map];rewrite app_nil_r;reflexivity|].
 change(sizes(records ds hash nshards ks(record ds hash nshards p a))=sizes p++map(fun k=>length(namesAt ds k))(a::ks)).
 rewrite IHks,record_sizes,<-app_assoc;reflexivity.
Qed.
Theorem slots_spec ds hash nshards ks:forall p,
 slots(records ds hash nshards ks p)=slots p++concat(map(fun k=>indexed k 0(namesAt ds k))ks).
Proof.
 induction ks;intro p;[cbn[records fold_left map concat];rewrite app_nil_r;reflexivity|].
 change(slots(records ds hash nshards ks(record ds hash nshards p a))=slots p++concat(map(fun k=>indexed k 0(namesAt ds k))(a::ks))).
 rewrite IHks,record_slots,<-app_assoc;reflexivity.
Qed.
End SourcePredictChunk.
Print Assumptions SourcePredictChunk.sizes_spec.
Print Assumptions SourcePredictChunk.slots_spec.
