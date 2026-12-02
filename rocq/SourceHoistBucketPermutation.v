(** The stable bucket schedule contains every original position exactly once. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia Sorting.Permutation.
From ConLeche Require Import SourceHoistTargetBounds SourceHoistBuckets.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistBucketPermutation.
Lemma append_distinct A(xs ys:list A):NoDup xs->NoDup ys->
 (forall x,In x xs->~In x ys)->NoDup(xs++ys).
Proof.
 intro First;induction First as[|x xs Absent Distinct IH];intros Last Apart;cbn[app];[exact Last|constructor].
 - rewrite in_app_iff;intros[There|There];[exact(Absent There)|exact(Apart x(or_introl eq_refl)There)].
 - apply IH;[exact Last|intros y Here;apply Apart;right;exact Here].
Qed.
Theorem row_distinct target size position:NoDup(SourceHoistBuckets.row target size position).
Proof.
 unfold SourceHoistBuckets.row;apply append_distinct.
 - apply NoDup_filter,seq_NoDup.
 - destruct(nth position target None);repeat constructor;intro Empty;contradiction.
 - intros k Member;apply SourceHoistBuckets.bucket_members in Member;destruct Member as[Inside Read].
   destruct(nth position target None)eqn:Here;[intro Empty;contradiction|].
   intros[Same|Empty];[subst k;congruence|contradiction].
Qed.
Lemma flat_distinct A B(f:A->list B)xs:NoDup xs->
 (forall x,In x xs->NoDup(f x))->
 (forall x y z,In x xs->In y xs->x<>y->In z(f x)->~In z(f y))->NoDup(flat_map f xs).
Proof.
 intro Distinct;induction Distinct as[|x xs Absent Distinct IH];intros Each Apart;cbn[flat_map];[constructor|].
 apply append_distinct.
 - apply Each;left;reflexivity.
 - apply IH.
   + intros y Here;apply Each;right;exact Here.
   + intros y z k Here There Different;apply Apart;try assumption;right;assumption.
 - intros z Here There;apply in_flat_map in There;destruct There as[y[Member InRow]].
   apply(Apart x y z(or_introl eq_refl)(or_intror Member));[intro Same;subst y;contradiction|exact Here|exact InRow].
Qed.
Theorem emit_distinct target size:NoDup(SourceHoistBuckets.emit target size).
Proof.
 unfold SourceHoistBuckets.emit;apply flat_distinct.
 - apply seq_NoDup.
 - intros;apply row_distinct.
 - intros p q k P Q Different;apply SourceHoistBuckets.row_disjoint;apply in_seq in P,Q;lia.
Qed.
Theorem permutation target size:SourceHoistTargetBounds.TargetBelow size target->
 Permutation(SourceHoistBuckets.emit target size)(seq 0 size).
Proof.
 intro Bound;apply NoDup_Permutation;[apply emit_distinct|apply seq_NoDup|].
 intro k;rewrite SourceHoistBuckets.emitted_members by exact Bound;rewrite in_seq;lia.
Qed.
End SourceHoistBucketPermutation.
Print Assumptions SourceHoistBucketPermutation.permutation.
