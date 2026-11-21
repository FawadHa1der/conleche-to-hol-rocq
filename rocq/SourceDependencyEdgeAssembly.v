(** Actual fine-chunk grouping and coarse-bucket assembly compute each
    record's complete ascending dependent list. No external graph or
    edge-uniqueness premise is used. *)
From Stdlib Require Import Lists.List Sorting.Sorted Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourcePredictionCoverage SourceDependencyChunkIndex
 SourceDependencyGroups SourceDependencyGroupedChunk SourceDependencyBuckets
 SourceDependencyBucketRead SourceDependentsChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyEdgeAssembly.
Module P:=SourcePredictionCoverage.
Module I:=SourceDependencyChunkIndex.
Module G:=SourceDependencyGroups.
Module C:=SourceDependencyGroupedChunk.
Module B:=SourceDependencyBuckets.
Module R:=SourceDependencyBucketRead.
Module D:=SourceDependentsChunk.
Section Source.
Variables(hash:Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Declaration)(n parts fine:nat).
Definition edge pair:=B.run n parts(G.groups(C.run hash base gate ds(fst pair)(snd pair))).
Definition edges:=map edge(P.chunkBounds n fine).
Definition chunk r:=D.run edges r(I.low n parts r)(I.high n parts r).
Definition dependents key:=filter(C.member hash base gate ds key)(seq 0 n).
Theorem bounded:0<parts->forall r,D.Bounded r(I.low n parts r)edges.
Proof.
 intros Parts r;unfold edges,D.Bounded;rewrite Forall_forall.
 intros es Member;apply in_map_iff in Member as[pair[<- Pair]];intros bucket At.
 assert(High:snd pair<=n).
 {unfold P.chunkBounds in Pair;apply in_map_iff in Pair as[t[<- Present]];cbn[snd];apply Nat.le_min_l. }
 pose proof(R.chunk_bounds hash base gate ds n parts(fst pair)(snd pair)r Parts High bucket At)as Bounds.
 eapply Forall_impl;[|exact Bounds];intros g Range;exact(proj1 Range).
Qed.
Lemma payload key pair:0<parts->key<n->
 D.payload(I.index n parts key)key(edge pair)=filter(C.member hash base gate ds key)(P.recordsOf pair).
Proof.
 intros Parts Inside;destruct(R.complete hash base gate ds n parts(fst pair)(snd pair)key Parts Inside)as[bucket[At Payload]].
 unfold D.payload,edge;rewrite At;exact Payload.
Qed.
Lemma filter_chunks A(keep:A->bool)xss:concat(map(filter keep)xss)=filter keep(concat xss).
Proof. induction xss;[reflexivity|cbn[map concat];rewrite filter_app,IHxss;reflexivity]. Qed.
Theorem complete key:0<parts->0<fine->key<n->
 nth_error(chunk(I.index n parts key))(key-I.low n parts(I.index n parts key))=Some(dependents key).
Proof.
 intros Parts Fine Inside;destruct(I.contained n parts key Parts Inside)as[Low High].
 unfold chunk;rewrite(D.complete edges _ _ _ (bounded Parts _)key Low High).
 unfold edges;rewrite map_map.
 assert(Payloads:map(fun pair=>D.payload(I.index n parts key)key(edge pair))(P.chunkBounds n fine)=
 map(fun pair=>filter(C.member hash base gate ds key)(P.recordsOf pair))(P.chunkBounds n fine)).
 {apply map_ext;intro pair;apply payload;assumption. }
 rewrite Payloads;rewrite<-map_map.
 rewrite filter_chunks,(P.chunks n fine Fine);reflexivity.
Qed.
Theorem no_duplicate key:NoDup(dependents key).
Proof. apply NoDup_filter;apply seq_NoDup. Qed.
Theorem ascending key:StronglySorted Nat.lt(dependents key).
Proof. apply C.filter_strict;apply C.sequence_strict. Qed.
End Source.
End SourceDependencyEdgeAssembly.
Print Assumptions SourceDependencyEdgeAssembly.complete.
