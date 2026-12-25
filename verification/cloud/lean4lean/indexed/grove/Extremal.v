(** Two sites can agree on size, checking, rounds, depth and result,
    yet their local inlining prices are arbitrarily far apart.
    Moving a single numeral past copies of the identity attains both
    sharp bounds on depth savings. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomView.
From Least Require Compute.
From Weave Require Import Witness.
From Weave Require Pair PairCert Iter.
From Grove Require Measure Admit Inline Erase Eval Affine.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint pad n x:=match n with 0=>x | S k=>push (num 1) (pad k x) end.
Definition small n w:=pad n (push (num w) base).
Definition large n w:=push (num w) (pad n base).

Lemma sizes n x : size (pad n x)=6*n+size x.
Proof. induction n;cbn [size cost pad];lia. Qed.

Lemma checks n x : Admit.peak (pad n x)=Admit.peak x.
Proof. induction n;[reflexivity|]. exact IHn. Qed.

Lemma count n x : uses (pad n x)=uses x.
Proof.
  induction n;[reflexivity|]. change (1*uses (pad n x)=uses x). now rewrite IHn,Nat.mul_1_l.
Qed.

Lemma stage n x h : Erase.cost x=Erase.active h -> Erase.cost (pad n x)=Erase.active (n+h).
Proof.
  intro active. induction n as [|n ih];[assumption|].
  change (Erase.scale 1 (Erase.cost (pad n x))=Erase.active (S n+h)).
  now rewrite ih.
Qed.

Lemma alpha n x : Affine.overhead (pad n x)=n+Affine.overhead x.
Proof.
  induction n;[reflexivity|].
  change (S (1*Affine.overhead (pad n x))=S n+Affine.overhead x).
  rewrite IHn. lia.
Qed.

Definition profile x n w:=
  size x=2*w+8+6*n /\ Eval.rounds x=w+2 /\ Eval.depth x=n+4 /\
  forall f,Pair.executes b op b Iter.pass (top x) [] id f <-> 2<=f.

Theorem lower n w : 1<=w -> profile (small n w) n w /\ Affine.save (small n w)=w-1.
Proof.
  intro pos. unfold small.
  assert (d:Eval.depth (pad n (push (num w) base))=n+4).
  { unfold Eval.depth. rewrite (@stage n (push (num w) base) 1) by (destruct w;[lia|reflexivity]).
    lia. }
  assert (u:uses (pad n (push (num w) base))=w).
  { rewrite count. change (w*1=w). lia. }
  split.
  - unfold profile,Eval.rounds. rewrite d,u,sizes. cbn [size cost]. repeat split;try lia;
      rewrite Admit.exact,checks;destruct w;cbn [Admit.peak Admit.height];lia.
  - unfold Affine.save. rewrite Affine.batches,alpha,u,d.
    change (n+S (w*0)+w+2-(n+4)=w-1). lia.
Qed.

Theorem upper n w : 1<=w ->
  profile (large n w) n w /\ Affine.save (large n w)=(w-1)*(n+1).
Proof.
  intro pos. unfold large.
  assert (d:Eval.depth (push (num w) (pad n base))=n+4).
  { unfold Eval.depth. change (Erase.cost (push (num w) (pad n base))) with
       (Erase.scale w (Erase.cost (pad n base))).
    rewrite (@stage n base 0 eq_refl). destruct w;[lia|cbn [Erase.scale];lia]. }
  assert (u:uses (push (num w) (pad n base))=w).
  { change (w*uses (pad n base)=w). rewrite count. change (w*1=w). lia. }
  split.
  - unfold profile,Eval.rounds. rewrite d,u. cbn [size cost]. rewrite sizes. change (size base) with 4.
    repeat split;try lia;rewrite Admit.exact;cbn [Admit.peak];rewrite checks;
      destruct w;cbn [Admit.peak Admit.height];lia.
  - unfold Affine.save. rewrite Affine.batches,u,d.
    change (S (w*Affine.overhead (pad n base))+w+2-(n+4)=(w-1)*(n+1)).
    rewrite alpha. change (Affine.overhead base) with 0. nia.
Qed.

Definition local x:=Compute.need [] (PairCert.inline b op Iter.pass (top x) id).

Theorem distance n w : 1<=w ->
  local (large n w)=local (small n w)+(w-1)*n.
Proof.
  intro pos. destruct (@lower n w pos) as ((_&_&dl&_)&sl).
  destruct (@upper n w pos) as ((_&_&dh&_)&sh).
  unfold local. rewrite !(@Affine.inline [] _ id Witness.typed),dl,dh,sl,sh. nia.
Qed.

Theorem arbitrary n :
  exists x y,profile x n 2 /\ profile y n 2 /\ local y=local x+n /\
    forall mode f,whnf_method (checker_mode mode f (Eval.table x) []) empty_context (Pair.query id)=
      whnf_method (checker_mode mode f (Eval.table y) []) empty_context (Pair.query id).
Proof.
  pose proof (proj1 (@lower n 2 ltac:(lia))) as left.
  pose proof (proj1 (@upper n 2 ltac:(lia))) as right.
  exists (small n 2),(large n 2). split;[assumption|]. split;[assumption|]. split.
  - rewrite (@distance n 2 ltac:(lia)). lia.
  - destruct left as (_&l&d&_). destruct right as (_&r&e&_).
    intros mode f. now rewrite !Eval.method,l,d,r,e.
Qed.

Print Assumptions sizes.
Print Assumptions checks.
Print Assumptions count.
Print Assumptions stage.
Print Assumptions alpha.
Print Assumptions lower.
Print Assumptions upper.
Print Assumptions distance.
Print Assumptions arbitrary.
