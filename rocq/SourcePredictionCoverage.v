(** Exact source chunk bounds cover every record once in order. The
    driver's computed counters are therefore the declaration prefix sums. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceInstallSkel SourcePredictChunk SourcePredictionAssembly.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePredictionCoverage.
Import SourcePredictChunk SourcePredictionAssembly.
Definition width n parts:=(n+parts-1)/parts.
Definition chunkBounds n parts:=map(fun t=>(Nat.min n(t*width n parts),Nat.min n(t*width n parts+width n parts)))(seq 0 parts).
Definition recordsOf pair:=seq(fst pair)(snd pair-fst pair).
Definition predictions ds hash parts:=map(fun pair=>predictChunk ds hash parts(fst pair)(snd pair))(chunkBounds(length ds)parts).
Lemma covered n parts:0<parts->n<=parts*width n parts.
Proof.
 intro Positive;unfold width;pose proof(Nat.div_mod(n+parts-1)parts(ltac:(lia)))as Div.
 pose proof(Nat.mod_upper_bound(n+parts-1)parts(ltac:(lia)))as Mod;lia.
Qed.
Lemma intervals(f:nat->nat)count:(forall a b,a<=b->f a<=f b)->forall t,
 concat(map(fun k=>seq(f k)(f(S k)-f k))(seq t count))=seq(f t)(f(t+count)-f t).
Proof.
 intro Mono;induction count;intro t.
 - cbn[seq map concat];rewrite Nat.add_0_r,Nat.sub_diag;reflexivity.
 - cbn[seq map concat];rewrite IHcount.
   replace(S t+count)with(t+S count)by lia.
   pose proof(Mono t(S t)(ltac:(lia)))as First.
   pose proof(Mono(S t)(t+S count)(ltac:(lia)))as Last.
   symmetry;replace(f(t+S count)-f t)with((f(S t)-f t)+(f(t+S count)-f(S t)))by lia.
   rewrite seq_app;replace(f t+(f(S t)-f t))with(f(S t))by lia;reflexivity.
Qed.
Theorem chunks n parts:0<parts->concat(map recordsOf(chunkBounds n parts))=seq 0 n.
Proof.
 intro Positive;unfold chunkBounds;rewrite map_map.
 assert(Shape:map(fun x=>recordsOf(Nat.min n(x*width n parts),Nat.min n(x*width n parts+width n parts)))(seq 0 parts)=
 map(fun k=>seq(Nat.min n(k*width n parts))(Nat.min n(S k*width n parts)-Nat.min n(k*width n parts)))(seq 0 parts)).
 {apply map_ext;intro k;unfold recordsOf;cbn[fst snd];rewrite Nat.mul_succ_l,Nat.add_comm;reflexivity. }
 rewrite Shape,intervals.
 - cbn[Nat.mul Nat.add];rewrite Nat.min_0_r,(Nat.min_l n(parts*width n parts)(covered n parts Positive)),Nat.sub_0_r;reflexivity.
 - intros a b Le;apply Nat.min_le_compat_l,Nat.mul_le_mono_r;exact Le.
Qed.
Lemma chunk_sizes ds hash parts pair:
 sizes(predictChunk ds hash parts(fst pair)(snd pair))=map(fun k=>length(namesAt ds k))(recordsOf pair).
Proof. unfold predictChunk;rewrite sizes_spec;reflexivity. Qed.
Lemma sizes_chunks ds hash parts pairs:
 concat(map(fun pair=>sizes(predictChunk ds hash parts(fst pair)(snd pair)))pairs)=
 map(fun k=>length(namesAt ds k))(concat(map recordsOf pairs)).
Proof.
 induction pairs;[reflexivity|cbn[map concat];rewrite chunk_sizes,IHpairs,map_app;reflexivity].
Qed.
Lemma sequence_succ count:forall start,seq(S start)count=map S(seq start count).
Proof. induction count;intro start;[reflexivity|cbn[seq map];rewrite IHcount;reflexivity]. Qed.
Lemma declarations ds:map(fun k=>length(namesAt ds k))(seq 0(length ds))=
 map(fun d=>length(SourceInstallSkel.predictSlots d))ds.
Proof.
 induction ds as[|d ds IH];[reflexivity|].
 cbn[length seq map namesAt nth_error];rewrite sequence_succ,map_map;f_equal;exact IH.
Qed.
Theorem sizes_actual ds hash parts:0<parts->
 concat(map sizes(predictions ds hash parts))=map(fun d=>length(SourceInstallSkel.predictSlots d))ds.
Proof.
 intro Positive;unfold predictions;rewrite map_map,sizes_chunks,chunks by exact Positive;apply declarations.
Qed.
Theorem consistent ds hash parts:Forall Consistent(predictions ds hash parts).
Proof. unfold predictions;apply Forall_forall;intros p Member;apply in_map_iff in Member as[pair[<- _]];apply chunk. Qed.
Theorem counters ds hash parts:0<parts->
 visibility(assemble(predictions ds hash parts))=prefixes(map(fun d=>length(SourceInstallSkel.predictSlots d))ds)0.
Proof.
 intro Positive;rewrite(proj1(assembled(predictions ds hash parts)(consistent ds hash parts))),(sizes_actual ds hash parts Positive);reflexivity.
Qed.
End SourcePredictionCoverage.
Print Assumptions SourcePredictionCoverage.chunks.
Print Assumptions SourcePredictionCoverage.counters.
