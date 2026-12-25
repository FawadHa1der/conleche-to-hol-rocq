(** Depth costs add when operators are composed. Call counts multiply.
    A numeral acting on an operator raises the latter count to a power. *)
From Stdlib Require Import List Arith Bool Lia.
From Joint Require Import Arrows BottomView.
From Weave Require Prefix.
From Weave Require Import Witness.
From Chord Require NumeralStep.
From Chord Require Import Triple Action.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition scales t d m:=forall u h w, acts u h w ->
  acts (Arrows.app t u) (d+h) (m*w).

Lemma numeral a k : 1<=k -> scales (num a k) 1 k.
Proof.
  destruct k as [|k];[lia|]. intros _ u h w op.
  pose proof op as [pos use].
  split;[rewrite Nat.mul_succ_l;lia|]. intro y.
  destruct (use (Triple.iter k u y)) as (z&tr&tail).
  exists z. split.
  - exact (@NumeralStep.zero a (S k) h u y _ tr).
  - replace (S k*w-1) with (w-1+k*w) by (rewrite Nat.mul_succ_l;lia).
    intros mode env ps g x f m hit le.
    apply (@compose z (Triple.iter k u y) y h _ _ tail (@Action.iter u h w op k y));[assumption|lia].
Qed.

Lemma repeat_action t d m : scales t d m ->
  forall n u h w,acts u h w ->
    acts (Triple.iter n t u) (n*d+h) (m^n*w).
Proof.
  intros scale n u h w base. induction n as [|n ih].
  - now rewrite Nat.pow_0_r,Nat.mul_1_l.
  - rewrite Nat.pow_succ_r',<-Nat.mul_assoc. replace (S n*d+h) with (d+(n*d+h)) by lia.
    exact (scale _ _ _ ih).
Qed.

Lemma lift a n t d m : scales t d m ->
  scales (Arrows.app (num a n) t) (S (n*d)) (m^n).
Proof.
  intros scale u h w base.
  apply (@Action.wrap _ (Triple.iter n t u) (n*d+h) (m^n*w));[|now apply repeat_action].
  intros y z tr. exact (@NumeralStep.one a n _ t u z y tr).
Qed.

Fixpoint sum j i:=match i with
  | 0=>1
  | S l=>S (j*sum j l)
  end.


Lemma tower i j k : 1<=k ->
  scales (Triple.iter i (num op j) (num b k)) (sum j i) (k^(j^i)).
Proof.
  intro pos. induction i as [|i ih].
  - rewrite Nat.pow_0_r,Nat.pow_1_r. now apply numeral.
  - rewrite Nat.pow_succ_r, (Nat.mul_comm j (j^i)), Nat.pow_mul_r by lia. exact (@lift op j _ _ _ ih).
Qed.

Theorem transform i j k : 1<=k ->
  scales (Triple.transform i j k) (S (sum j i)) (k^(j^i)).
Proof.
  intros pos u h w base.
  apply (@Action.wrap _ (Arrows.app (Triple.iter i (num op j) (num b k)) u)
    (sum j i+h) (k^(j^i)*w)).
  - intros y z tr. exact (@NumeralStep.two hi i _ (num op j) (num b k) z u y tr).
  - exact (@tower i j k pos u h w base).
Qed.

Theorem apply_to_variable i j k : 1<=k ->
  acts (Arrows.app (Triple.transform i j k) (var 0)) (S (sum j i)) (k^(j^i)).
Proof.
  intro pos. pose proof (@transform i j k pos _ _ _ variable) as use.
  now rewrite Nat.add_0_r,Nat.mul_1_r in use.
Qed.

Print Assumptions numeral.
Print Assumptions repeat_action.
Print Assumptions lift.
Print Assumptions tower.
Print Assumptions transform.
Print Assumptions apply_to_variable.
