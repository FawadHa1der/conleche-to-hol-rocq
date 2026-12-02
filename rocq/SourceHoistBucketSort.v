(** Stable bucket emission realizes the unique lexicographic source sort. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia Sorting.Permutation Sorting.Sorted.
From ConLeche Require Import SourceHoistSort SourceHoistTargetBounds SourceHoistBuckets SourceHoistBucketPermutation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistBucketSort.
Definition Before target a b:=SourceHoistSort.Key.leb(SourceHoistSort.key target a)(SourceHoistSort.key target b)=true.
Lemma sorted_sequence n:forall first,StronglySorted Nat.lt(seq first n).
Proof.
 induction n;intro first;cbn[seq];[constructor|constructor;[apply IHn|]].
 apply Forall_forall;intros k Member;apply in_seq in Member;lia.
Qed.
Lemma sorted_filter A R test(xs:list A):StronglySorted R xs->StronglySorted R(filter test xs).
Proof.
 intro Ordered;induction Ordered as[|x xs Tail IH Head];cbn[filter];[constructor|].
 destruct(test x);[constructor;[exact IH|]|exact IH].
 apply Forall_forall;intros y Member;apply filter_In in Member;apply(proj1(Forall_forall _ _)Head y);tauto.
Qed.
Lemma sorted_append A R(xs ys:list A):StronglySorted R xs->StronglySorted R ys->
 (forall x y,In x xs->In y ys->R x y)->StronglySorted R(xs++ys).
Proof.
 intro First;induction First as[|x xs Tail IH Head];intros Last Apart;cbn[app];[exact Last|constructor].
 - apply IH;[exact Last|intros a b Here There;apply Apart;[right;exact Here|exact There]].
 - apply Forall_forall;intros y Member;apply in_app_iff in Member;destruct Member as[Before|After].
   + exact(proj1(Forall_forall _ _)Head y Before).
   + apply Apart;[left;reflexivity|exact After].
Qed.
Lemma bucket_keys_sorted target position xs:
 Forall(fun k=>nth k target None=Some position)xs->StronglySorted Nat.lt xs->StronglySorted(Before target)xs.
Proof.
 intros Meanings Ordered;revert Meanings;induction Ordered as[|k xs Tail IH Head];intro Meanings;[constructor|].
 inversion Meanings as[|key rest Meaning Remaining];subst;constructor;[apply IH;exact Remaining|].
 apply Forall_forall;intros l Member.
 pose proof(proj1(Forall_forall _ _)Remaining l Member)as Other;pose proof(proj1(Forall_forall _ _)Head l Member)as Later.
 unfold Before,SourceHoistSort.key;rewrite Meaning,Other;apply SourceHoistSort.Key.le_spec;lia.
Qed.
Theorem bucket_sorted target size position:StronglySorted(Before target)(SourceHoistBuckets.bucket target size position).
Proof.
 apply bucket_keys_sorted with(position:=position).
 - apply Forall_forall;intros k Member;apply SourceHoistBuckets.bucket_members in Member;tauto.
 - unfold SourceHoistBuckets.bucket;apply sorted_filter,sorted_sequence.
Qed.
Theorem row_sorted target size position:StronglySorted(Before target)(SourceHoistBuckets.row target size position).
Proof.
 unfold SourceHoistBuckets.row;apply sorted_append.
 - apply bucket_sorted.
 - destruct(nth position target None);repeat constructor.
 - intros k l Member Own;pose proof(SourceHoistBuckets.bucket_key target size position k Member)as Key.
   destruct(nth position target None)eqn:Read;[contradiction|].
   destruct Own as[Same|False];[subst l|contradiction].
   unfold Before;rewrite Key;unfold SourceHoistSort.key;rewrite Read;apply SourceHoistSort.Key.le_spec;lia.
Qed.
Lemma row_key target size position k:position<size->In k(SourceHoistBuckets.row target size position)->
 exists side,SourceHoistSort.key target k=(position,side,k).
Proof.
 intros Position Member;apply SourceHoistBuckets.row_members in Member;[|exact Position].
 destruct Member as[Inside[Moved|[Same Unmoved]]];unfold SourceHoistSort.key.
 - rewrite Moved;exists 0;reflexivity.
 - subst k;rewrite Unmoved;exists 1;reflexivity.
Qed.
Theorem rows_before target size p q k l:p<size->q<size->p<q->
 In k(SourceHoistBuckets.row target size p)->In l(SourceHoistBuckets.row target size q)->Before target k l.
Proof.
 intros P Q Order K L;destruct(row_key target size p k P K)as[a A];destruct(row_key target size q l Q L)as[b B].
 unfold Before;rewrite A,B;apply SourceHoistSort.Key.le_spec;lia.
Qed.
Lemma rows_sorted target size n:forall first,first+n<=size->
 StronglySorted(Before target)(flat_map(SourceHoistBuckets.row target size)(seq first n)).
Proof.
 induction n as[|n IH];intros first Bound;cbn[seq flat_map];[constructor|].
 apply sorted_append.
 - apply row_sorted.
 - apply IH;lia.
 - intros k l K L;apply in_flat_map in L;destruct L as[q[Q L]];apply in_seq in Q.
   apply(rows_before target size first q k l);try assumption;lia.
Qed.
Theorem emitted_sorted target size:StronglySorted(Before target)(SourceHoistBuckets.emit target size).
Proof. unfold SourceHoistBuckets.emit;apply rows_sorted;lia. Qed.
Lemma keys_sorted target xs:StronglySorted(Before target)xs->
 StronglySorted(fun a b=>SourceHoistSort.Key.leb a b=true)(map(SourceHoistSort.key target)xs).
Proof.
 intro Ordered;induction Ordered as[|x xs Tail IH Head];cbn[map];[constructor|constructor;[exact IH|]].
 apply Forall_forall;intros y Member;apply in_map_iff in Member;destruct Member as[k[Same Inside]];subst y.
 exact(proj1(Forall_forall _ _)Head k Inside).
Qed.
Theorem exact_source_order target size:SourceHoistTargetBounds.TargetBelow size target->
 SourceHoistSort.order target size=SourceHoistBuckets.emit target size.
Proof.
 intro Bound;unfold SourceHoistSort.order.
 rewrite(SourceHoistSort.sort_unique(map(SourceHoistSort.key target)(seq 0 size))
  (map(SourceHoistSort.key target)(SourceHoistBuckets.emit target size))).
 - rewrite map_map;rewrite(map_ext(fun k=>SourceHoistSort.position(SourceHoistSort.key target k))(fun k=>k)(SourceHoistSort.position_key target));apply map_id.
 - apply Permutation_map,Permutation_sym,SourceHoistBucketPermutation.permutation;exact Bound.
 - apply keys_sorted,emitted_sorted.
Qed.
End SourceHoistBucketSort.
Print Assumptions SourceHoistBucketSort.exact_source_order.
