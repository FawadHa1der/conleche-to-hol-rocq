(** A gap of exponential width immediately before the binary peak. *)
From Stdlib Require Import List Arith Lia.
From Count Require Import Chain.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma positive n : 0<2^n.
Proof. apply Nat.neq_0_lt_0, Nat.pow_nonzero. lia. Qed.

Lemma ceiling t : chain t -> forall n,length t<=S n -> forall x,In x t -> x<=2^n.
Proof.
  induction 1 as [|t u v h ih i j];intros n len x inside.
  - destruct inside as [<-|[]]. pose proof (positive n). lia.
  - cbn [length] in len. destruct n as [|n].
    + destruct t;[contradiction|cbn in len;lia].
    + specialize (ih n ltac:(lia)). rewrite Nat.pow_succ_r'.
      destruct inside as [<-|m];[pose proof (ih u i);pose proof (ih v j)|pose proof (ih x m)];lia.
Qed.

Lemma smaller t n u v : chain t -> length t<=S (S n) ->
  In u t -> In v t -> u<>v -> u<=2^n \/ v<=2^n.
Proof.
  intros h size i j diff. destruct h as [|t a b h l r].
  - destruct i as [<-|[]],j as [bad|[]];contradiction.
  - cbn [length] in size. pose proof (@ceiling _ h n ltac:(lia)) as bound.
    destruct i as [<-|i];[|left;now apply bound].
    destruct j as [<-|j];[contradiction|right;now apply bound].
Qed.

Theorem gap t : chain t -> forall n,length t<=S (S (S n)) ->
  forall x,In x t -> x=4*2^n \/ x<=3*2^n.
Proof.
  induction 1 as [|t u v h ih i j];intros n len x inside.
  - destruct inside as [<-|[]]. right. pose proof (positive n). lia.
  - cbn [length] in len.
    pose proof (@ceiling _ h (S n) ltac:(lia)) as bound. rewrite Nat.pow_succ_r' in bound.
    destruct inside as [<-|inside];[|right;pose proof (bound x inside);lia].
    destruct (Nat.eq_dec u v) as [->|diff].
    + destruct n as [|n].
      * specialize (bound v j). cbn in bound|-*. lia.
      * specialize (ih n ltac:(lia) v j). rewrite Nat.pow_succ_r'. lia.
    + right. pose proof (@smaller _ n u v h ltac:(lia) i j diff).
      pose proof (bound u i). pose proof (bound v j). lia.
Qed.

Theorem possible n d : fits (S (S n)) d -> S d=4*2^n \/ S d<=3*2^n.
Proof. intros (t & h & len & i). exact (@gap t h n len (S d) i). Qed.

Lemma powers n : exists t,chain t /\ length t=S n /\ In (2^n) t.
Proof.
  induction n as [|n (t & h & size & i)].
  - exists [1]. split;[constructor|]. split;[reflexivity|now left].
  - exists ((2^n+2^n)::t). split;[now apply next|].
    split;[cbn [length];congruence|]. left. rewrite Nat.pow_succ_r'. lia.
Qed.

Theorem runner_up n : fits (S (S n)) (3*2^n-1).
Proof.
  destruct (powers n) as (t & h & len & i). set (a:=2^n) in *.
  pose proof (positive n) as pos. fold a in pos.
  exists (((a+a)+a)::(a+a)::t). split.
  - apply next;[now apply next|now left|now right].
  - split;[cbn [length];lia|left;lia].
Qed.

Print Assumptions positive.
Print Assumptions ceiling.
Print Assumptions smaller.
Print Assumptions gap.
Print Assumptions possible.
Print Assumptions powers.
Print Assumptions runner_up.
