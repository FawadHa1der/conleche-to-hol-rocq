(** The finite source buckets have exactly the head/tail/next update made by
    the original append loop. Equalities are pointwise; no extensionality axiom
    or injectivity of declaration expressions is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceHoistBuckets SourceHoistLinks.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistBucketPrefix.
Definition head target size position:=hd_error(SourceHoistBuckets.bucket target size position).
Definition tail target size position:=match SourceHoistBuckets.bucket target size position with
 |[]=>None|first::rest=>Some(last(first::rest)0)end.
Definition link target size node:=match nth node target None with
 |None=>None|Some position=>SourceHoistLinks.after(SourceHoistBuckets.bucket target size position)node end.
Lemma distinct target size position:NoDup(SourceHoistBuckets.bucket target size position).
Proof. unfold SourceHoistBuckets.bucket;apply NoDup_filter,seq_NoDup. Qed.
Lemma fresh target size position:~In size(SourceHoistBuckets.bucket target size position).
Proof. rewrite SourceHoistBuckets.bucket_members;lia. Qed.
Lemma last_default(first:nat)rest a b:last(first::rest)a=last(first::rest)b.
Proof. revert first;induction rest as[|next rest IH];intro first;[reflexivity|apply IH]. Qed.
Lemma last_append(entries:list nat)added default:last(entries++[added])default=added.
Proof. induction entries as[|first rest IH];[reflexivity|destruct rest;cbn in *;auto]. Qed.
Lemma selected target size position:nth size target None=Some position->
 SourceHoistBuckets.bucket target(S size)position=SourceHoistBuckets.bucket target size position++[size].
Proof.
 intro Read;rewrite SourceHoistBuckets.bucket_extend;unfold SourceHoistBuckets.selectedAt;rewrite Read,Nat.eqb_refl;reflexivity.
Qed.
Lemma unchanged target size position:
 nth size target None<>Some position->
 SourceHoistBuckets.bucket target(S size)position=SourceHoistBuckets.bucket target size position.
Proof.
 intro Different;rewrite SourceHoistBuckets.bucket_extend.
 assert(FalseTest:SourceHoistBuckets.selectedAt target position size=false).
 { destruct(SourceHoistBuckets.selectedAt target position size)eqn:Test;[|reflexivity].
   apply SourceHoistBuckets.at_spec in Test;contradiction. }
 rewrite FalseTest,app_nil_r;reflexivity.
Qed.
Theorem empty_heads target position:head target 0 position=None.
Proof. reflexivity. Qed.
Theorem empty_tails target position:tail target 0 position=None.
Proof. reflexivity. Qed.
Theorem empty_links target node:link target 0 node=None.
Proof. unfold link;destruct(nth node target None);reflexivity. Qed.
Theorem unmoved target size:nth size target None=None->
 (forall p,head target(S size)p=head target size p)/\
 (forall p,tail target(S size)p=tail target size p)/\
 (forall p,link target(S size)p=link target size p).
Proof.
 intro Read;assert(Same:forall p,SourceHoistBuckets.bucket target(S size)p=SourceHoistBuckets.bucket target size p).
 { intro p;apply unchanged;rewrite Read;discriminate. }
 split;[intro p;unfold head;rewrite Same;reflexivity|split].
 - intro p;unfold tail;rewrite Same;reflexivity.
 - intro p;unfold link;destruct(nth p target None);[rewrite Same|];reflexivity.
Qed.
Theorem selected_heads target size position:nth size target None=Some position->forall p,
 head target(S size)p=if Nat.eqb p position then
   match head target size p with None=>Some size|Some first=>Some first end
  else head target size p.
Proof.
 intros Read p;destruct(Nat.eqb p position)eqn:Same.
 - apply Nat.eqb_eq in Same;subst p;unfold head;rewrite(selected target size position Read).
   destruct(SourceHoistBuckets.bucket target size position);reflexivity.
 - apply Nat.eqb_neq in Same;unfold head;rewrite unchanged;[reflexivity|rewrite Read;congruence].
Qed.
Theorem selected_tails target size position:nth size target None=Some position->forall p,
 tail target(S size)p=if Nat.eqb p position then Some size else tail target size p.
Proof.
 intros Read p;destruct(Nat.eqb p position)eqn:Same.
 - apply Nat.eqb_eq in Same;subst p;unfold tail;rewrite(selected target size position Read).
   destruct(SourceHoistBuckets.bucket target size position)as[|first rest];[reflexivity|].
   change(Some(last((first::rest)++[size])0)=Some size);rewrite last_append;reflexivity.
 - apply Nat.eqb_neq in Same;unfold tail;rewrite unchanged;[reflexivity|rewrite Read;congruence].
Qed.
Lemma tail_meaning target size position lastNode:tail target size position=Some lastNode->
 In lastNode(SourceHoistBuckets.bucket target size position)/\nth lastNode target None=Some position.
Proof.
 unfold tail;destruct(SourceHoistBuckets.bucket target size position)as[|first rest]eqn:Bucket;[discriminate|].
 intro Value;injection Value as Same;subst lastNode.
 assert(Member:In(last(first::rest)0)(first::rest))by apply SourceHoistLinks.last_member.
 split;[exact Member|].
 assert(BucketMember:In(last(first::rest)0)(SourceHoistBuckets.bucket target size position)).
 { rewrite Bucket;exact Member. }
 apply SourceHoistBuckets.bucket_members in BucketMember;exact(proj2 BucketMember).
Qed.
Theorem selected_links target size position:nth size target None=Some position->forall node,
 link target(S size)node=match tail target size position with None=>link target size node
 |Some previous=>if Nat.eqb node previous then Some size else link target size node end.
Proof.
 intros Read node;unfold tail;destruct(SourceHoistBuckets.bucket target size position)as[|first rest]eqn:Bucket.
 - unfold link;destruct(nth node target None)as[p|]eqn:Node;[|reflexivity].
   destruct(Nat.eq_dec p position)as[Same|Different].
   + subst p;rewrite(selected target size position Read),Bucket;apply SourceHoistLinks.append_empty.
   + rewrite unchanged;[reflexivity|rewrite Read;congruence].
 - assert(LastRead:nth(last(first::rest)0)target None=Some position).
   { assert(Member:In(last(first::rest)0)(SourceHoistBuckets.bucket target size position)).
     { rewrite Bucket;apply SourceHoistLinks.last_member. }
     apply SourceHoistBuckets.bucket_members in Member;tauto. }
   unfold link;destruct(nth node target None)as[p|]eqn:Node.
   + destruct(Nat.eq_dec p position)as[Same|Different].
     * subst p;rewrite(selected target size position Read),Bucket.
       rewrite SourceHoistLinks.append_nonempty.
       -- rewrite(last_default first rest size 0);reflexivity.
       -- rewrite <-Bucket;apply distinct.
     * rewrite unchanged by(rewrite Read;congruence).
       destruct(Nat.eqb node(last(first::rest)0))eqn:Same;[|reflexivity].
       apply Nat.eqb_eq in Same;subst node;rewrite LastRead in Node;congruence.
   + destruct(Nat.eqb node(last(first::rest)0))eqn:Same;[|reflexivity].
     apply Nat.eqb_eq in Same;subst node;rewrite LastRead in Node;discriminate.
Qed.
End SourceHoistBucketPrefix.
Print Assumptions SourceHoistBucketPrefix.selected_links.
