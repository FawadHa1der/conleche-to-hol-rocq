(** The exact depsChunk edge-array loop appends each group to its computed
    chunkOf bucket. Reading any present bucket is its ordered filter. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyGroups SourceDependencyChunkIndex
 SourcePredictChunk SourcePredictBuckets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyBuckets.
Module G:=SourceDependencyGroups.
Module I:=SourceDependencyChunkIndex.
Module P:=SourcePredictChunk.
Module B:=SourcePredictBuckets.
Definition step n parts (edges:list(list G.Group))(g:G.Group):=
 P.modify (I.index n parts(fst g))(fun old=>old++[g])edges.
Definition emit n parts gs edges:=fold_left(step n parts)gs edges.
Definition run n parts gs:=emit n parts gs(repeat[]parts).
Definition selects n parts bucket(g:G.Group):=bucket=?I.index n parts(fst g).
Theorem size n parts gs:forall edges,length(emit n parts gs edges)=length edges.
Proof.
 induction gs;intro edges;[reflexivity|].
 change(length(emit n parts gs(step n parts edges a))=length edges).
 rewrite IHgs;apply B.modify_length.
Qed.
Theorem read n parts gs:forall edges bucket old,nth_error edges bucket=Some old->
 nth_error(emit n parts gs edges)bucket=Some(old++filter(selects n parts bucket)gs).
Proof.
 induction gs as[|g rest IH];intros edges bucket old At.
 - cbn[emit fold_left filter];rewrite app_nil_r;exact At.
 - change(nth_error(emit n parts rest(step n parts edges g))bucket=Some(old++filter(selects n parts bucket)(g::rest))).
   pose proof(B.modify_at _ edges(I.index n parts(fst g))(fun old=>old++[g])bucket)as Next.
   fold(step n parts edges g)in Next.
   rewrite At in Next;unfold selects;destruct(bucket=?I.index n parts(fst g))eqn:Selected;cbn[option_map]in Next.
   + rewrite(IH _ bucket(old++[g])Next);cbn[filter];unfold selects;rewrite Selected,<-app_assoc;reflexivity.
   + rewrite(IH _ bucket old Next);cbn[filter];unfold selects;rewrite Selected;reflexivity.
Qed.
Theorem complete n parts gs:length(run n parts gs)=parts /\ forall bucket,bucket<parts->
 nth_error(run n parts gs)bucket=Some(filter(selects n parts bucket)gs).
Proof.
 split;[unfold run;rewrite size,repeat_length;reflexivity|].
 intros bucket Inside;unfold run;rewrite(read n parts gs _ bucket[](B.repeat_at _ []parts bucket Inside));reflexivity.
Qed.
End SourceDependencyBuckets.
Print Assumptions SourceDependencyBuckets.complete.
