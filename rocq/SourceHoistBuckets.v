(** Stable bucket order used by the actual hoist_bucket/hoist_emit loops.
    Each moved position appears in its selected bucket; unmoved positions
    follow that bucket selectedAt their original position. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia Sorting.Permutation.
From ConLeche Require Import SourceHoistWalk SourceHoistTargetBounds SourceHoistSort.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistBuckets.
Definition selectedAt(target:SourceHoistWalk.Target)bucket position:=
 match nth position target None with None=>false|Some t=>Nat.eqb t bucket end.
Definition bucket target size position:=filter(selectedAt target position)(seq 0 size).
Definition row target size position:=bucket target size position++
 match nth position target None with None=>[position]|Some _=>[]end.
Definition emit target size:=flat_map(row target size)(seq 0 size).
Lemma at_spec target position k:selectedAt target position k=true<->nth k target None=Some position.
Proof. unfold selectedAt;destruct(nth k target None)as[t|];[rewrite Nat.eqb_eq;split;congruence|split;discriminate]. Qed.
Theorem bucket_members target size position k:
 In k(bucket target size position)<->k<size/\nth k target None=Some position.
Proof.
 unfold bucket;rewrite filter_In,at_spec,in_seq;split.
 - intros[[Low High] Read];split;[lia|exact Read].
 - intros[High Read];split;[split;lia|exact Read].
Qed.
Theorem bucket_extend target size position:
 bucket target(S size)position=bucket target size position++if selectedAt target position size then[size]else[].
Proof. unfold bucket;rewrite seq_S,filter_app;cbn[filter Nat.add];destruct(selectedAt target position size);reflexivity. Qed.
Theorem bucket_key target size position k:
 In k(bucket target size position)->SourceHoistSort.key target k=(position,0,k).
Proof. rewrite bucket_members;intros[_ Read];unfold SourceHoistSort.key;rewrite Read;reflexivity. Qed.
Lemma bounded_read size target:
 SourceHoistTargetBounds.TargetBelow size target->forall k,
 match nth k target None with None=>True|Some t=>t<size end.
Proof.
 intro Bound;induction Bound as[|slot target Head Tail IH];intro k.
 - rewrite nth_overflow by(cbn;lia);exact I.
 - destruct k;cbn[nth];[exact Head|apply IH].
Qed.
Theorem row_members target size position k:position<size->
 In k(row target size position)<->k<size/\
 (nth k target None=Some position\/(k=position/\nth k target None=None)).
Proof.
 intro Position;unfold row;rewrite in_app_iff,bucket_members.
 destruct(nth position target None)as[t|]eqn:Read;cbn[In];split;intros H.
 - destruct H as[[Inside Found]|False];[auto|contradiction].
 - destruct H as[Inside[Found|[Same None]]];[auto|subst k;rewrite Read in None;discriminate].
 - destruct H as[[Inside Found]|[Same|False]];[auto|subst k;auto|contradiction].
 - destruct H as[Inside[Found|[Same None]]];[auto|right;left;congruence].
Qed.
Theorem row_disjoint target size p q k:p<size->q<size->p<>q->
 In k(row target size p)->~In k(row target size q).
Proof.
 intros P Q Different;rewrite !row_members by assumption;intros[_[A|[A B]]][_ [C|[C D]]];congruence.
Qed.
Theorem emitted_members target size k:SourceHoistTargetBounds.TargetBelow size target->
 In k(emit target size)<->k<size.
Proof.
 intro Bound;unfold emit;rewrite in_flat_map;split.
 - intros[p[Position Member]];apply in_seq in Position;apply row_members in Member;[tauto|lia].
 - intro Inside;destruct(nth k target None)as[t|]eqn:Read.
   + assert(Target:t<size)by(pose proof(bounded_read size target Bound k)as Limit;rewrite Read in Limit;exact Limit).
     exists t;split;[apply in_seq;lia|apply row_members;[exact Target|auto]].
   + exists k;split;[apply in_seq;lia|apply row_members;[exact Inside|auto]].
Qed.
End SourceHoistBuckets.
Print Assumptions SourceHoistBuckets.emitted_members.
