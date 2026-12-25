(** Complete arithmetic classification for three Church factors >= 2.
    The round count is a hypothesis of this model. The operational
    realization in a particular environment is a separate obligation. *)
From Stdlib Require Import Arith Lia NArith.
From LeanPort Require Import WhnfPolicy.
From Count Require Limits.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition count a b c := c^(b^a)+2.
Definition split a b c := normal_whnf_rounds<count a b c<=eager_whnf_rounds.

Definition price d c := (N.of_nat c^N.of_nat d+2)%N.
Definition gap d c := (100000<price d c<=1000000)%N.

Lemma binary a b c : split a b c <-> gap (b^a) c.
Proof.
  unfold split, count, gap, price.
  rewrite <-Nat.compare_lt_iff,<-Nat.compare_le_iff,!Nat2N.inj_compare,
    N.compare_lt_iff,N.compare_le_iff,Limits.normal_cost,Limits.eager_cost,
    Nat2N.inj_add,Nat2N.inj_pow.
  reflexivity.
Qed.

Lemma monotone d c y : c<=y -> (price d c<=price d y)%N.
Proof.
  intro le. unfold price. apply N.add_le_mono_r,N.pow_le_mono_l.
  now rewrite <-N.compare_le_iff,<-Nat2N.inj_compare,Nat.compare_le_iff.
Qed.

Lemma window d c l h :
  (price d l<=100000)%N -> (100000<price d (S l))%N ->
  (price d h<=1000000)%N -> (1000000<price d (S h))%N ->
  (gap d c <-> S l<=c<=h).
Proof.
  unfold gap. intros low above high beyond. split.
  - intros [n e]. split.
    + destruct (le_dec c l) as [le|gt];[pose proof (@monotone d c l le)|];lia.
    + destruct (le_dec (S h) c) as [le|gt];[pose proof (@monotone d (S h) c le)|];lia.
  - intros [lo hi]. pose proof (@monotone d (S l) c lo).
    pose proof (@monotone d c h hi). lia.
Qed.

Lemma four c : gap 4 c <-> 18<=c<=31.
Proof. apply (@window 4 c 17 31);vm_compute;easy. Qed.
Lemma eight c : gap 8 c <-> 5<=c<=5.
Proof. apply (@window 8 c 4 5);vm_compute;easy. Qed.
Lemma nine c : gap 9 c <-> 4<=c<=4.
Proof. apply (@window 9 c 3 4);vm_compute;easy. Qed.
Lemma sixteen c : gap 16 c <-> 3<=c<=2.
Proof. apply (@window 16 c 2 2);vm_compute;easy. Qed.

Lemma cutoff d c : 2<=c -> gap d c -> d<20.
Proof.
  intros base [_ hi]. destruct (le_dec 20 d) as [le|gt];[|lia].
  assert (lower:(price 20 2<=price d 2)%N).
  { unfold price. apply N.add_le_mono_r,N.pow_le_mono_r;[discriminate|].
    now rewrite <-N.compare_le_iff,<-Nat2N.inj_compare,Nat.compare_le_iff. }
  assert (over:(1000000<price 20 2)%N) by (vm_compute;easy).
  pose proof (@monotone d 2 c base). lia.
Qed.

Lemma middle a b : 2<=a -> 2<=b -> b^a<20 -> a<=4 /\ b<=4.
Proof.
  intros x y le. split.
  - destruct (le_dec 5 a) as [big|];[|lia].
    pose proof (@Nat.pow_le_mono 2 5 b a ltac:(lia) y big) as bound.
    change (32<=b^a) in bound. lia.
  - destruct (le_dec 5 b) as [big|];[|lia].
    pose proof (@Nat.pow_le_mono 5 2 b a ltac:(lia) big x) as bound.
    change (25<=b^a) in bound. lia.
Qed.

Theorem exact a b c : 2<=a -> 2<=b -> 2<=c ->
  (split a b c <-> (a=2 /\ b=2 /\ 18<=c<=31) \/ (a=2 /\ b=3 /\ c=4) \/ (a=3 /\ b=2 /\ c=5)).
Proof.
  intros x y z. rewrite binary. split.
  - intro ok. pose proof (cutoff z ok) as bound.
    destruct (@middle a b x y bound) as [u v].
    assert (a=2 \/ a=3 \/ a=4) as [->|[->| ->]] by lia;
      assert (b=2 \/ b=3 \/ b=4) as [->|[->| ->]] by lia;
      vm_compute in bound;try lia;
      first [apply four in ok|apply eight in ok|apply nine in ok|apply sixteen in ok];lia.
  - intros [[-> [-> ok]]|[[-> [-> ->]]|[-> [-> ->]]]].
    + now apply four.
    + apply nine. lia.
    + apply eight. lia.
Qed.

Theorem minimum a b c : 2<=a -> 2<=b -> 2<=c -> split a b c ->
  9<=a+b+c /\ (a+b+c=9 -> a=2 /\ b=3 /\ c=4).
Proof. intros x y z. rewrite (@exact a b c x y z). lia. Qed.

Theorem witness : split 2 3 4.
Proof. apply binary,nine. lia. Qed.

Lemma cost : N.of_nat (count 2 3 4)=262146%N.
Proof. unfold count. rewrite Nat2N.inj_add,Nat2N.inj_pow. vm_compute. reflexivity. Qed.

Print Assumptions binary.
Print Assumptions monotone.
Print Assumptions window.
Print Assumptions four.
Print Assumptions eight.
Print Assumptions nine.
Print Assumptions sixteen.
Print Assumptions cutoff.
Print Assumptions middle.
Print Assumptions exact.
Print Assumptions minimum.
Print Assumptions witness.
Print Assumptions cost.
