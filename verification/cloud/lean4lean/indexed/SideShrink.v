(** Between successive coordinates of a query we can discard all
    but seven units. A level of depth six cannot bridge such a gap.
    Handle the case of at most three nonzero coordinates here. *)
From Stdlib Require Import List Arith Lia Bool.
From Joint Require Import SideGrid SideTransfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition squeeze a b n := if n<?b then n else n-(b-(a+7)).
Definition split_at x a b := forall z,In z (0::x) -> z<=a \/ b<=z.

Lemma step x a b : split_at x a b -> preserves x (squeeze a b).
Proof.
  intro gap. unfold squeeze. split;[destruct (0<?b);lia|]. split.
  - intros z i mem small. specialize (gap _ mem).
    destruct (Nat.ltb_spec (z+i) b),(Nat.ltb_spec z b);lia.
  - intros m n (r & i & u & p & ->) (s & j & v & q & ->) lt.
    pose proof (gap r u). pose proof (gap s v).
    destruct (Nat.ltb_spec (r+i) b),(Nat.ltb_spec (s+j) b);lia.
Qed.

Lemma compose x f g : preserves x f -> preserves (map f x) g ->
  preserves x (fun i=>g (f i)).
Proof.
  intros [z [move rank]] [z' [move' rank']].
  assert (mem:forall a,In a (0::x) -> In (f a) (0::map f x)).
  { intros a [<-|hit];[left;auto|right;now apply in_map]. }
  assert (live:forall n,active x n -> active (map f x) (f n)).
  { intros n (a & i & hit & small & ->). exists (f a),i. auto. }
  split;[congruence|]. split.
  - intros a i hit low. rewrite move by auto. now apply move';auto.
  - intros m n u v lt. apply rank';auto.
Qed.

Definition shrink a b c n := squeeze 0 a (squeeze a b (squeeze b c n)).

Lemma sound x a b c : a<=b -> b<=c ->
  (forall r,In r x -> r=0 \/ r=a \/ r=b \/ r=c) -> preserves x (shrink a b c).
Proof.
  intros ab bc all. unfold shrink. apply (@compose x (squeeze b c) (fun i=>squeeze 0 a (squeeze a b i))).
  - apply step. intros r [<-|mem];[lia|specialize (all r mem);lia].
  - apply (@compose _ (squeeze a b) (squeeze 0 a)).
    + apply step. intros z [<-|hit];[lia|].
      apply in_map_iff in hit as [r [<- mem]]. specialize (all r mem).
      unfold squeeze. destruct (Nat.ltb_spec r c);lia.
    + apply step. intros z [<-|hit];[lia|].
      apply in_map_iff in hit as [s [<- m]]. apply in_map_iff in m as [r [<- mem]].
      specialize (all r mem). unfold squeeze.
      destruct (Nat.ltb_spec r c);match goal with |- context[if ?u <? b then _ else _] => destruct (Nat.ltb_spec u b) end;lia.
Qed.

Lemma code a b c : a<=b -> b<=c ->
  In (shrink a b c a) digits /\
  exists j k, In j digits /\ In k digits /\
    shrink a b c b=shrink a b c a+j /\ shrink a b c c=shrink a b c a+j+k.
Proof.
  intros ab bc. unfold digits,shrink.
  assert (fixed:forall p q n,n<=p -> squeeze p q n=n).
  { intros p q n le. unfold squeeze. destruct (Nat.ltb_spec n q);lia. }
  rewrite (fixed b c a ab),(fixed b c b (le_n _)),(fixed a b a (le_n _)).
  split.
  - apply in_seq. unfold squeeze. rewrite Nat.ltb_irrefl. lia.
  - assert (near:forall p q,p<=q -> p<=squeeze p q q<=p+7).
    { intros p q le. unfold squeeze. rewrite Nat.ltb_irrefl. lia. }
    assert (linear:forall p q n,q<=n -> squeeze p q n+q=squeeze p q q+n).
    { intros p q n ge. unfold squeeze. rewrite Nat.ltb_irrefl,(proj2 (Nat.ltb_ge n q) ge). lia. }
    pose proof (near a b ab) as j.
    pose proof (near b c bc) as k.
    pose proof (linear a b (squeeze b c c) (proj1 k)) as l.
    pose proof (linear 0 a (squeeze a b b) (proj1 j)) as r.
    pose proof (linear 0 a (squeeze a b (squeeze b c c)) ltac:(lia)) as t.
    exists (squeeze a b b-a),(squeeze b c c-b). rewrite !in_seq. lia.
Qed.

Lemma ordered a b c x : a<=b -> b<=c -> In x (perm a b c) ->
  exists f,preserves x f /\ In (map f x) rows.
Proof.
  intros ab bc here. set (f:=shrink a b c).
  assert (all:forall r,In r x -> r=0 \/ r=a \/ r=b \/ r=c).
  { intros r mem. cbn [perm absent app In] in here.
    repeat destruct here as [<-|here];cbn [In] in mem;intuition congruence. }
  pose proof (@sound x a b c ab bc all) as safe.
  exists f. split;[exact safe|]. destruct (@code a b c ab bc) as (i & j & k & jm & km & bj & ck).
  unfold rows. apply in_flat_map. exists (f a). split;[exact i|]. apply in_flat_map.
  exists j. split;[exact jm|]. apply in_flat_map. exists k. split;[exact km|].
  fold f in bj,ck. rewrite <-ck,<-bj. pose proof (proj1 safe) as zero. fold f in zero.
  cbn [perm absent app In] in here.
  repeat destruct here as [<-|here];try contradiction;
    cbn [map];rewrite zero;cbn [perm absent app In];tauto.
Qed.

Theorem cover m y z t : y=0 \/ z=0 ->
  exists f,preserves [m;y;z;t] f /\ In (map f [m;y;z;t]) rows.
Proof.
  assert (sort:forall r, exists a b c,a<=b /\ b<=c /\
      In [m;0;r;t] (perm a b c) /\ In [m;r;0;t] (perm a b c)).
  { intro r. destruct (le_dec m r),(le_dec r t),(le_dec m t);try lia;
    first [exists m,r,t;split;[lia|split;[lia|]]
          |exists m,t,r;split;[lia|split;[lia|]]
          |exists r,m,t;split;[lia|split;[lia|]]
          |exists r,t,m;split;[lia|split;[lia|]]
          |exists t,m,r;split;[lia|split;[lia|]]
          |exists t,r,m;split;[lia|split;[lia|]]];
    cbn [perm absent app In];tauto. }
  intros [->| ->].
  - destruct (sort z) as (a & b & c & u & v & l & _). exact (ordered u v l).
  - destruct (sort y) as (a & b & c & u & v & _ & l). exact (ordered u v l).
Qed.

Print Assumptions step.
Print Assumptions compose.
Print Assumptions sound.
Print Assumptions code.
Print Assumptions ordered.
Print Assumptions cover.
