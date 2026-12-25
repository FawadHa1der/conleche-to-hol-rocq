(** Sharp thresholds for the doubling family at the actual policy limits.
    Arithmetic uses the previously checked binary values of both caps. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView.
From Count Require Limits.
From Least Require DoubleRun.
From Weave Require Pair Iter Square Walk.
From Weave Require Import Witness.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition bound mode := match mode with NormalReduction=>16 | EagerReduction=>19 end.

Lemma binary mode :
  (2^N.of_nat (bound mode)+2<=N.of_nat (whnf_round_limit mode)<
    2^(N.of_nat (bound mode)+1)+2)%N.
Proof.
  destruct mode;cbn [whnf_round_limit];[rewrite Limits.normal_cost|rewrite Limits.eager_cost];
    vm_compute;split;[discriminate|reflexivity|discriminate|reflexivity].
Qed.

Lemma fits mode n : 2^n+2<=whnf_round_limit mode <-> n<=bound mode.
Proof.
  destruct (binary mode) as [lo hi].
  assert (toN:N.of_nat (2^n+2)=(2^N.of_nat n+2)%N)
    by (rewrite Nat2N.inj_add,Nat2N.inj_pow;reflexivity).
  split;intro le.
  - destruct (le_dec n (bound mode));[assumption|].
    assert (big:(2^(N.of_nat (bound mode)+1)<=2^N.of_nat n)%N)
      by (apply N.pow_le_mono_r;lia). lia.
  - assert (small:(2^N.of_nat n<=2^N.of_nat (bound mode))%N)
      by (apply N.pow_le_mono_r;lia). lia.
Qed.

Theorem exact mode n f ps g p :
  whnf_method (checker_mode mode f (Walk.table n) ps) g (Pair.query p)=
    if (n<=?bound mode) && (n+3<=?f) then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite Walk.method. pose proof (fits mode n) as criterion.
  destruct (Nat.leb_spec (2^n+2) (whnf_round_limit mode)) as [enough|few], (Nat.leb_spec n (bound mode)) as [small|big];try reflexivity;exfalso.
  - exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ big (proj1 criterion enough))).
  - exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ few (proj2 criterion small))).
Qed.

Theorem split :
  DoubleRun.size (Square.top 17)=140 /\
  Pair.executes b op b Iter.pass (Square.top 17) [] id 2 /\
  (forall f,whnf f (Walk.table 17) [] empty_context (Pair.query id)=Decline OutOfFuel) /\
  (forall f,whnf_method (checker_mode EagerReduction f (Walk.table 17) []) empty_context (Pair.query id)=
    if 20<=?f then Accept (body id) else Decline OutOfFuel).
Proof.
  split;[now rewrite Square.linear|]. split;[apply Square.exact,le_n|]. split.
  - intro f. rewrite Walk.public.
    assert (bad:~2^17+2<=whnf_round_limit NormalReduction) by (rewrite fits;cbn [bound];lia).
    rewrite (proj2 (Nat.leb_gt _ _) ((proj1 (Nat.nle_gt _ _)) bad)). reflexivity.
  - intro f. rewrite exact. reflexivity.
Qed.

Print Assumptions binary.
Print Assumptions fits.
Print Assumptions exact.
Print Assumptions split.
