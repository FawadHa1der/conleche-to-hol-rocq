(** The circuit model admits useless and out-of-order registers.
    Rearrange all sums strictly above their operands, sharing equal
    values, and discard the part above the target. Lists are newest
    first, so an increasing addition chain is sorted by [gt]. *)
From Stdlib Require Import List Arith Lia Sorting.Sorted.
From Count Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma positive t : chain t -> forall x,In x t -> 0<x.
Proof.
  induction 1 as [|t u v ok ih hu hv].
  - intros x [<-|[]]. lia.
  - intros x [<-|in_tail];[pose proof (ih u hu);lia|now apply ih].
Qed.

Lemma above h t x : StronglySorted gt (h::t) -> h<x ->
  StronglySorted gt (x::h::t).
Proof.
  intros sorted taller. constructor;[assumption|].
  inversion sorted as [|? ? _ all];subst. constructor;[exact taller|].
  apply Forall_forall. intros y hit.
  apply Forall_forall with (x:=y) in all;[lia|exact hit].
Qed.

Lemma insert t : chain t -> StronglySorted gt t ->
  forall u v,In u t -> In v t ->
    exists s,chain s /\ StronglySorted gt s /\ length s<=S (length t) /\
             forall x,In x s <-> In x ((u+v)::t).
Proof.
  induction 1 as [|t a b original ih left right];intros sorted u v hu hv.
  - destruct hu as [<-|[]]. destruct hv as [<-|[]].
    exists ((1+1)::[1]). split;[apply next;[constructor|now left|now left]|].
    split;[apply above;[assumption|lia]|]. split;reflexivity.
  - assert (full:chain ((a+b)::t)) by (apply next;assumption).
    destruct (Nat.lt_trichotomy (a+b) (u+v)) as [lt|[eq|gt0]].
    + exists ((u+v)::(a+b)::t).
      split;[apply next;assumption|]. split;[now apply above|].
      split;[reflexivity|reflexivity].
    + exists ((a+b)::t). split;[exact full|]. split;[assumption|].
      split;[lia|]. intro x. rewrite <-eq. cbn [In]. tauto.
    + pose proof (@positive _ full u hu) as pu.
      pose proof (@positive _ full v hv) as pv.
      destruct hu as [eq|hu];[lia|]. destruct hv as [eq|hv];[lia|].
      inversion sorted as [|? ? tail bound];subst.
      destruct (ih tail u v hu hv) as (s & good & order & size & mem).
      exists ((a+b)::s). split.
      * apply next;[exact good|apply mem;now right|apply mem;now right].
      * split.
        -- constructor;[exact order|]. apply Forall_forall. intros x hit.
           apply mem in hit as [<-|old];[exact gt0|].
           now apply Forall_forall with (x:=x) in bound.
        -- split;[cbn [length];lia|]. intro x. cbn [In]. rewrite mem. cbn [In]. tauto.
Qed.

Lemma arrange t : chain t ->
  exists s,chain s /\ StronglySorted gt s /\ length s<=length t /\
           forall x,In x s <-> In x t.
Proof.
  induction 1 as [|t u v ok ih left right].
  - exists [1]. split;[constructor|]. split;[repeat constructor|]. split;reflexivity.
  - destruct ih as (s & good & sorted & size & mem).
    destruct (@insert s good sorted u v (proj2 (mem u) left) (proj2 (mem v) right))
      as (r & valid & order & len & seen).
    exists r. split;[assumption|]. split;[assumption|].
    split;[cbn [length];lia|]. intro x. rewrite seen. cbn [In]. now rewrite mem.
Qed.

Lemma suffix t x : chain t -> StronglySorted gt t -> In x t ->
  exists s,chain s /\ StronglySorted gt s /\ length s<=length t /\ hd 0 s=x.
Proof.
  induction 1 as [|t u v good ih left right];intros sorted hit.
  - destruct hit as [<-|[]]. exists [1]. auto using root.
  - destruct hit as [<-|hit].
    + exists ((u+v)::t). split;[now apply next|]. auto.
    + inversion sorted as [|? ? order _];subst.
      destruct (ih order hit) as (s & ok & ord & size & top).
      exists s. split;[exact ok|]. split;[exact ord|]. split;[cbn [length];lia|exact top].
Qed.

Theorem normal n d : fits n d <->
  exists t,chain t /\ length t<=S n /\ StronglySorted gt t /\ hd 0 t=S d.
Proof.
  split.
  - intros (t & ok & budget & target).
    destruct (arrange ok) as (s & good & order & len & mem).
    destruct (@suffix s (S d) good order (proj2 (mem _) target))
      as (r & valid & sorted & size & top).
    exists r. split;[assumption|]. split;[lia|auto].
  - intros (t & ok & budget & _ & target).
    exists t. split;[exact ok|]. split;[exact budget|].
    destruct t as [|h t];[discriminate|]. now left.
Qed.

Print Assumptions positive.
Print Assumptions above.
Print Assumptions insert.
Print Assumptions arrange.
Print Assumptions suffix.
Print Assumptions normal.
