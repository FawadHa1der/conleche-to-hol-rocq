(** Bucket assignment preserves every key's complete payload and derives
    the exact subtraction bounds used later by dependentsChunk. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceDependencyBuckets SourceDependencyChunkIndex SourceDependencyGroups SourceDependencyGroupKeys
 SourceDependencyGroupBounds SourceDependencyGroupedChunk.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDependencyBucketRead.
Module B:=SourceDependencyBuckets.
Module G:=SourceDependencyGroups.
Module K:=SourceDependencyGroupKeys.
Module C:=SourceDependencyGroupedChunk.
Module I:=SourceDependencyChunkIndex.
Lemma selected_payload n parts key gs:
 K.collect key(filter(B.selects n parts(I.index n parts key))gs)=K.collect key gs.
Proof.
 induction gs as[|[d members]rest IH];[reflexivity|].
 cbn[filter];destruct(B.selects n parts(I.index n parts key)(d,members))eqn:Bucket.
 - cbn[K.collect];rewrite IH;reflexivity.
 - cbn[K.collect];assert(Different:(key=?d)=false).
   {apply Nat.eqb_neq;intro Equal;subst d;unfold B.selects in Bucket;cbn[fst]in Bucket;rewrite Nat.eqb_refl in Bucket;discriminate. }
   rewrite Different;exact IH.
Qed.
Theorem complete hash base gate ds n parts lo hi key:
 0<parts->key<n->exists bucket,
 nth_error(B.run n parts(G.groups(C.run hash base gate ds lo hi)))(I.index n parts key)=Some bucket /\
 K.collect key bucket=filter(C.member hash base gate ds key)(seq lo(hi-lo)).
Proof.
 intros Parts Inside;exists(filter(B.selects n parts(I.index n parts key))(G.groups(C.run hash base gate ds lo hi)));split.
 - apply(proj2(B.complete n parts _) _ (I.bounded n parts key Parts Inside)).
 - rewrite selected_payload,(K.read _ key(proj1(C.complete hash base gate ds lo hi))).
   exact(proj2(C.complete hash base gate ds lo hi)key).
Qed.
Theorem bounds n parts gs:0<parts->Forall(fun g:G.Group=>fst g<n)gs->forall r,
 Forall(fun g:G.Group=>I.low n parts r<=fst g /\ fst g<I.high n parts r)
 (filter(B.selects n parts r)gs).
Proof.
 intros Parts Keys r;rewrite Forall_forall in *;intros[d members]Member.
 apply filter_In in Member;destruct Member as[Present Selected].
 unfold B.selects in Selected;cbn[fst]in Selected;apply Nat.eqb_eq in Selected;subst r.
 exact(I.contained n parts d Parts(Keys(d,members)Present)).
Qed.
Theorem chunk_bounds hash base gate ds n parts lo hi r:
 0<parts->hi<=n->forall bucket,
 nth_error(B.run n parts(G.groups(C.run hash base gate ds lo hi)))r=Some bucket->
 Forall(fun g:G.Group=>I.low n parts r<=fst g /\ fst g<I.high n parts r)bucket.
Proof.
 intros Parts High bucket At.
 assert(Inside:r<parts).
 {rewrite<-(proj1(B.complete n parts(G.groups(C.run hash base gate ds lo hi)))).
  apply nth_error_Some;rewrite At;discriminate. }
 rewrite(proj2(B.complete n parts _)r Inside)in At;injection At as Equal;subst bucket.
 apply bounds;[exact Parts|apply SourceDependencyGroupBounds.chunk;exact High].
Qed.
End SourceDependencyBucketRead.
Print Assumptions SourceDependencyBucketRead.complete.
Print Assumptions SourceDependencyBucketRead.chunk_bounds.
