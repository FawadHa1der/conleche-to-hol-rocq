(** Concatenating the actual coarse dependentsChunk results gives the
    complete n-entry scheduler array, including every empty chunk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceDependencyEdgeAssembly SourceDependencyChunkIndex
 SourceDependencyChunkInterval SourcePredictionCoverage SourceDependentsChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyArrayAssembly.
Module E:=SourceDependencyEdgeAssembly.
Module I:=SourceDependencyChunkIndex.
Module V:=SourceDependencyChunkInterval.
Module P:=SourcePredictionCoverage.
Section Source.
Variables(hash:Syntax.Name->nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate:nat)(ds:list Syntax.Declaration)(n parts fine:nat).
Definition values:=E.dependents hash base gate ds n.
Definition chunk:=E.chunk hash base gate ds n parts fine.
Definition run:=concat(map chunk(seq 0 parts)).
Theorem chunk_exact r:0<parts->0<fine->
 chunk r=map values(seq(I.low n parts r)(I.high n parts r-I.low n parts r)).
Proof.
 intros Parts Fine;apply nth_error_ext;intro j.
 destruct(Nat.lt_ge_cases j(I.high n parts r-I.low n parts r))as[Inside|Outside].
 - rewrite nth_error_map,(I.sequence_at _ _ j Inside);cbn[option_map].
   assert(Low:I.low n parts r<=I.low n parts r+j)by lia.
   assert(High:I.low n parts r+j<I.high n parts r)by lia.
   assert(Size:I.low n parts r+j<n)by(eapply Nat.lt_le_trans;[exact High|apply V.upper]).
   pose proof(E.complete hash base gate ds n parts fine(I.low n parts r+j)Parts Fine Size)as At.
   rewrite(V.index n parts r _ Parts Low High)in At.
   replace(I.low n parts r+j-I.low n parts r)with j in At by lia;exact At.
 - assert(Left:nth_error(chunk r)j=None).
   {apply nth_error_None;unfold chunk,E.chunk;rewrite SourceDependentsChunk.size;exact Outside. }
   rewrite Left;symmetry;apply nth_error_None;rewrite map_length,seq_length;exact Outside.
Qed.
Lemma mapped_concat A B(f:A->B)xss:concat(map(map f)xss)=map f(concat xss).
Proof. induction xss;[reflexivity|cbn[map concat];rewrite map_app,IHxss;reflexivity]. Qed.
Theorem exact:0<parts->0<fine->run=map values(seq 0 n).
Proof.
 intros Parts Fine;unfold run.
 assert(Chunks:map chunk(seq 0 parts)=map(fun pair=>map values(P.recordsOf pair))(P.chunkBounds n parts)).
 {unfold P.chunkBounds;rewrite map_map;apply map_ext;intro r;apply chunk_exact;assumption. }
 rewrite Chunks.
 rewrite<-map_map,mapped_concat,(P.chunks n parts Parts);reflexivity.
Qed.
Theorem size:0<parts->0<fine->length run=n.
Proof. intros Parts Fine;rewrite(exact Parts Fine),map_length,seq_length;reflexivity. Qed.
Theorem read key:0<parts->0<fine->key<n->nth_error run key=Some(values key).
Proof.
 intros Parts Fine Inside;rewrite(exact Parts Fine),nth_error_map,(I.sequence_at n 0 key Inside);reflexivity.
Qed.
End Source.
End SourceDependencyArrayAssembly.
Print Assumptions SourceDependencyArrayAssembly.exact.
