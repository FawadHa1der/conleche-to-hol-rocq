(** The two largest distinct expansion counts at arity k>=2. The gap
    grows by a factor of k per row. Attaining both counts in one table
    costs exactly one more row than attaining either separately. *)
From Stdlib Require Import List Arith Lia NArith.
From Bridge Require Double.
From Live Require Import Gates.
From Live Require Weights.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition cap k n := N.to_nat (Double.peak k n).

Lemma succ k n : cap k (S n)=S (k*cap k n).
Proof.
  unfold cap. cbn [Double.peak]. rewrite N2Nat.inj_succ,N2Nat.inj_mul,Nat2N.id.
  reflexivity.
Qed.

Lemma diff k n : cap k (S n)=cap k n+k^n.
Proof.
  induction n as [|n ih].
  - rewrite succ. change (cap k 0) with 0. rewrite Nat.pow_0_r. lia.
  - rewrite succ at 1. rewrite Nat.pow_succ_r'. pose proof (succ k n). nia.
Qed.

Lemma positive k n : 2<=k -> 0<k^n.
Proof. intro. apply Nat.neq_0_lt_0,Nat.pow_nonzero. lia. Qed.

Lemma sum_loss xs m b : (forall z,In z xs -> z+b<=m) ->
  total xs+length xs*b<=length xs*m.
Proof.
  unfold total. induction xs as [|x xs ih];intro bound;[cbn;lia|].
  specialize (ih (fun z i=>bound z (or_intror i))).
  specialize (bound x (or_introl eq_refl)).
  cbn [fold_right length]. rewrite !Nat.mul_succ_l. lia.
Qed.

Lemma sum_gap xs m b : (forall z,In z xs -> z=m \/ z+b<=m) ->
  total xs=length xs*m \/ total xs+b<=length xs*m.
Proof.
  unfold total. induction xs as [|x xs ih];intro bound;[now left|].
  specialize (ih (fun z i=>bound z (or_intror i))).
  specialize (bound x (or_introl eq_refl)).
  cbn [fold_right length]. rewrite Nat.mul_succ_l. lia.
Qed.

Lemma ceiling k t : circuit k t -> forall n,length t<=S n ->
  forall x,In x t -> x<=cap k n.
Proof.
  induction 1 as [|t xs ok ih len sub];intros n size x hit.
  - destruct hit as [<-|[]]. lia.
  - cbn [length] in size. destruct n as [|n].
    + pose proof (Weights.free ok). destruct t;[contradiction|cbn in size;lia].
    + specialize (ih n ltac:(lia)). destruct hit as [<-|hit].
      * rewrite succ.
        pose proof (@sum_loss xs (cap k n) 0
          (fun z i=>ltac:(rewrite Nat.add_0_r;exact (ih z (sub z i))))).
        nia.
      * rewrite diff. specialize (ih x hit). lia.
Qed.

Lemma smaller k t n u v : circuit k t -> length t<=S (S n) ->
  In u t -> In v t -> u<>v -> u<=cap k n \/ v<=cap k n.
Proof.
  intros h size i j ne. destruct h as [|t xs ok len sub].
  - destruct i as [<-|[]],j as [bad|[]];contradiction.
  - cbn [length] in size. pose proof (@ceiling _ _ ok n ltac:(lia)) as bound.
    destruct i as [<-|i];[|left;now apply bound].
    destruct j as [<-|j];[contradiction|right;now apply bound].
Qed.

Theorem gap k t : 2<=k -> circuit k t -> forall n,length t<=S (S (S n)) ->
  forall x,In x t -> x=cap k (S (S n)) \/ x+k^n<=cap k (S (S n)).
Proof.
  intro ar. induction 1 as [|t xs ok ih len sub];intros n size x hit.
  - destruct hit as [<-|[]]. right. rewrite diff,Nat.pow_succ_r'. nia.
  - cbn [length] in size.
    pose proof (@ceiling k t ok (S n) ltac:(lia)) as bound.
    destruct hit as [<-|hit];[|right;specialize (bound x hit);rewrite diff,Nat.pow_succ_r';nia].
    destruct (@Weights.pad k t xs ok len sub) as (ys & width & old & eq).
    rewrite <-eq,(succ k (S n)).
    destruct (in_dec Nat.eq_dec (cap k (S n)) t) as [top|missing].
    + (* Only the newest register can have the previous peak. *)
      assert (each:forall z,In z ys -> z=cap k (S n) \/ z+k^n<=cap k (S n)).
      { intros z i. destruct (Nat.eq_dec z (cap k (S n))) as [yes|no];[now left|right].
        pose proof (@smaller k t n z _ ok ltac:(lia) (old _ i) top no) as alt.
        rewrite diff in alt|-*. pose proof (@positive k n ar). lia. }
      pose proof (@sum_gap ys _ _ each) as alt. rewrite width in alt. lia.
    + (* The preceding table missed its peak. All k inputs incur the loss. *)
      right. destruct n as [|n].
      * assert (each:forall z,In z ys -> z+1<=cap k 1).
        { intros z i. specialize (bound z (old z i)).
          assert (z<>cap k 1) by (intro e;apply missing;rewrite <-e;now apply old).
          lia. }
        pose proof (@sum_loss ys _ _ each) as loss. rewrite width in loss.
        rewrite Nat.pow_0_r. nia.
      * assert (each:forall z,In z ys -> z+k^n<=cap k (S (S n))).
        { intros z i. specialize (ih n ltac:(lia) z (old z i)).
          destruct ih as [e|le];[exfalso;apply missing;rewrite <-e;now apply old|exact le]. }
        pose proof (@sum_loss ys _ _ each) as loss. rewrite width in loss.
        rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma copies x j : total (repeat x j)=j*x.
Proof.
  unfold total. induction j as [|j ih];[reflexivity|].
  cbn [repeat fold_right]. rewrite ih,Nat.mul_succ_l. lia.
Qed.

Lemma raise k t n : circuit k t -> In (cap k n) t ->
  circuit k (cap k (S n)::t).
Proof.
  intros ok i. rewrite succ,<-copies. apply gate;[assumption|now rewrite repeat_length|].
  intros x hit. apply repeat_spec in hit. now subst x.
Qed.

Lemma powers k n : exists t,circuit k t /\ length t=S n /\ In (cap k n) t.
Proof.
  induction n as [|n (t & ok & size & i)].
  - exists [0]. split;[constructor|]. split;[reflexivity|now left].
  - exists (cap k (S n)::t). split;[now apply raise|].
    split;[cbn [length];congruence|now left].
Qed.

(** Replace just one of the final k copies with the preceding peak. *)
Lemma runner k n : 2<=k ->
  exists t,circuit k t /\ length t=S (S (S n)) /\
    In (cap k (S (S n))-k^n) t /\ In (cap k (S n)) t.
Proof.
  intro ar. destruct (powers k n) as (t & ok & size & i).
  set (xs:=cap k n::repeat (cap k (S n)) (k-1)).
  exists (S (total xs)::cap k (S n)::t). split.
  - apply gate;[now apply raise|unfold xs;cbn [length];rewrite repeat_length;lia|].
    intros z [<-|hit];[now right|]. apply repeat_spec in hit. subst z. now left.
  - split;[cbn [length];lia|]. split;[left|right;now left].
    change (S (cap k n+total (repeat (cap k (S n)) (k-1)))=cap k (S (S n))-k^n).
    rewrite copies,(succ k (S n)). pose proof (diff k n). nia.
Qed.

Theorem second k n : 2<=k ->
  let p:=cap k (S (S n)) in
  fits k (S (S n)) (eq (p-k^n)) /\
  forall d,fits k (S (S n)) (eq d) -> d<p -> d<=p-k^n.
Proof.
  intros ar p. split.
  - destruct (@runner k n ar) as (t & ok & size & hit & _).
    exists t. split;[assumption|]. split;[lia|]. intros x <-. exact hit.
  - intros d (t & ok & size & hit) lt.
    pose proof (@gap k t ar ok n size d (hit _ eq_refl)). unfold p in *. lia.
Qed.

Theorem joint k n m : 2<=k ->
  let p:=cap k (S (S n)) in
  (fits k m (fun d=>d=p \/ d=p-k^n) <-> S (S (S n))<=m).
Proof.
  intros ar p. split.
  - intros (t & ok & size & hit).
    destruct (le_dec (S (S (S n))) m) as [le|lt];[exact le|].
    assert (room:cap k (S n)<p-k^n).
    { unfold p. rewrite (diff k (S n)),Nat.pow_succ_r'. pose proof (@positive k n ar). nia. }
    pose proof (@positive k n ar).
    pose proof (@smaller k t (S n) p (p-k^n) ok ltac:(lia)
      (hit _ (or_introl eq_refl)) (hit _ (or_intror eq_refl)) ltac:(lia)).
    lia.
  - intro budget. destruct (@runner k n ar) as (t & ok & size & hit & prev).
    exists (cap k (S (S n))::t). split;[now apply raise|].
    split;[cbn [length];lia|]. intros x [-> | ->];[now left|now right].
Qed.

Print Assumptions succ.
Print Assumptions diff.
Print Assumptions positive.
Print Assumptions sum_loss.
Print Assumptions sum_gap.
Print Assumptions ceiling.
Print Assumptions smaller.
Print Assumptions gap.
Print Assumptions copies.
Print Assumptions raise.
Print Assumptions powers.
Print Assumptions runner.
Print Assumptions second.
Print Assumptions joint.
