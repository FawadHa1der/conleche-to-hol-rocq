(** Without zero and one, deep type comparisons force an even
    larger round bill. Any input fitting either policy still checks
    at the minimum possible fuel. *)
From Stdlib Require Import List Arith Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView.
From Count Require Limits.
From Weave Require Import Witness.
From Weave Require Pair Iter.
From Grove Require Admit Eval.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint tower k:=match k with 0=>2 | S j=>2^tower j end.

Lemma left a b c : 2<=b -> c<=a -> 2^c<=b^a.
Proof. intros. apply Nat.pow_le_mono;lia. Qed.

Lemma right a b : 1<=a -> b<=b^a.
Proof.
  intro pos. destruct b;[lia|]. rewrite <- (Nat.pow_1_r (S b)) at 1.
  apply Nat.pow_le_mono_r;lia.
Qed.

Lemma weight q : good 2 q -> 2<=value q.
Proof.
  induction q as [r|l a r b];[trivial|]. intros [p t].
  cbn [value]. exact (Nat.le_trans _ _ _ (b t) (@right (value l) (value r) ltac:(pose proof (a p);lia))).
Qed.

Theorem deep q : good 2 q -> forall n k,
  n+S k<=Admit.height n q -> tower k<=value q.
Proof.
  induction q as [r|l il r ir].
  - intros ok n k big. cbn [Admit.height] in big. destruct r;lia.
  - intros [a b] n k tall. pose proof (weight l a) as p. pose proof (weight r b) as t.
    specialize (il a). specialize (ir b). cbn [Admit.height] in tall. cbn [value].
    destruct k as [|k].
    + exact (Nat.le_trans _ _ _ t (@right (value l) (value r) ltac:(lia))).
    + apply Nat.max_le_iff in tall as [here|there].
      * apply left;[assumption|]. assert (k=0) by lia. now subst k.
      * apply Nat.max_le_iff in there as [deeper|side].
        -- exact (@left _ _ _ t (il (S n) k ltac:(lia))).
        -- exact (Nat.le_trans _ _ _ (ir n (S k) side) (@right (value l) (value r) ltac:(lia))).
Qed.

Lemma positive x : valid 2 x -> 1<=uses x.
Proof.
  induction x as [|q y ih];[intro;apply le_n|]. intros [a b].
  cbn [uses]. pose proof (weight q a). specialize (ih b). nia.
Qed.

Theorem floor x k : valid 2 x -> S k<=Admit.peak x -> tower k<=uses x.
Proof.
  induction x as [|q y ih];[cbn [Admit.peak];lia|].
  intros [a b] tall. pose proof (weight q a). pose proof (positive y b).
  cbn [uses]. apply Nat.max_le_iff in tall as [p|t].
  - pose proof (@deep q a 0 k p) as bound. nia.
  - specialize (ih b t). nia.
Qed.

Lemma above mode : whnf_round_limit mode<tower 4.
Proof.
  assert (large:20<=tower 3).
  { change (20<=2^16). apply Nat.le_trans with (2^5);[change (20<=32);lia|].
    apply Nat.pow_le_mono_r;lia. }
  apply Nat.lt_le_trans with (2^20).
  - rewrite <-Nat.compare_lt_iff,Nat2N.inj_compare,N.compare_lt_iff,Nat2N.inj_pow.
    destruct mode;cbn [whnf_round_limit];rewrite ?Limits.normal_cost,?Limits.eager_cost;vm_compute;easy.
  - change (2^20<=2^tower 3). apply Nat.pow_le_mono_r;lia.
Qed.

Theorem fits x mode : valid 2 x -> Eval.rounds x<=whnf_round_limit mode ->
  Admit.peak x<=4 /\ forall f, Pair.executes b op b Iter.pass (top x) [] id f <-> 2<=f.
Proof.
  intros ok room. assert (bound:Admit.peak x<=4).
  { destruct (le_dec 5 (Admit.peak x)) as [tall|small];[|lia].
    exfalso. apply (Nat.lt_irrefl (whnf_round_limit mode)).
    eapply Nat.lt_le_trans;[apply above|]. eapply Nat.le_trans;[exact (@floor x 4 ok tall)|].
    exact (Nat.le_trans _ _ _ (Nat.le_add_r _ 2) room). }
  split;[assumption|]. intro f. rewrite Admit.exact. lia.
Qed.

Print Assumptions left.
Print Assumptions right.
Print Assumptions weight.
Print Assumptions deep.
Print Assumptions positive.
Print Assumptions floor.
Print Assumptions above.
Print Assumptions fits.
