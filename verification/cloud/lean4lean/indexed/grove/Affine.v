(** Sequential local work is affine in the cost of the installed
    operation. Its coefficient is the actual number of named calls.
    The intercept records every numeral batch, including repetitions. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import Arrows BottomWorld.
From Joint Require DLeafSimple.
From Least Require Compute.
From Weave Require Import Witness.
From Weave Require PairCert Iter.
From Grove Require Erase Inline Eval.
From Grove Require Import Forest Measure.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition work d:=@Measure.height nat S Inline.scale d.
Definition overhead:=work 0.
Definition save x:=Inline.batches x+2-Eval.depth x.

Section Affine.
Variable seed:nat.
Definition ground z d s w :=
  z=d+seed*w /\
  match s with
  | Erase.silent h=>w=0 /\ d=h
  | Erase.active h=>1<=w /\ h<=d /\ d+w<=1+w*h
  end.

Fixpoint related n : space nat n -> space nat n -> space Erase.stage n -> nat -> Prop :=
  match n return space nat n -> space nat n -> space Erase.stage n -> nat -> Prop with
  | 0=>ground
  | S k=>fun z d s w=>forall u v t r,related k u v t r ->
      related k (z u) (d v) (s t) (effect k w r)
  end.

Lemma tick_ok n z d s w : related n z d s w ->
  related n (@tick nat S n z) (@tick nat S n d) (@tick _ Erase.bump n s) w.
Proof.
  induction n as [|n ih] in z,d,s,w|-*.
  - destruct s;cbn [related tick Erase.bump space] in *;unfold ground;intuition nia.
  - intros ok u v t r arg. exact (ih _ _ _ _ (ok u v t r arg)).
Qed.

Lemma repeat_ok n z d s w u v t r i :
  related (S n) z d s w -> related n u v t r ->
  related n (repeat_fn i z u) (repeat_fn i d v) (repeat_fn i s t) (effect n (w^i) r).
Proof.
  intros fn arg. induction i as [|i ih].
  - rewrite Nat.pow_0_r,once. exact arg.
  - replace (w^S i) with (w*w^i) by reflexivity. rewrite twice.
    exact (fn _ _ _ _ ih).
Qed.

Lemma numeral n i :
  related (S n) (@church nat S Inline.scale n i) (@church nat S Inline.scale n i)
    (@church _ Erase.bump Erase.scale n i) i.
Proof.
  destruct n as [|n].
  - intros z d s w [eq data]. subst z.
    destruct s as [h|h],i as [|i];cbn [related church effect Erase.scale Inline.scale space] in *;unfold ground,Inline.scale;
      intuition nia.
  - intros z d s w op u v t r arg.
    exact (@tick_ok n _ _ _ _ (@repeat_ok n _ _ _ _ _ _ _ _ i op arg)).
Qed.

Lemma block_ok n q :
  related (S n) (@meaning nat S Inline.scale n q) (@meaning nat S Inline.scale n q)
    (@meaning _ Erase.bump Erase.scale n q) (value q).
Proof.
  induction q as [i|l L r R] in n|-*;[apply numeral|].
  exact (L (S n) _ _ _ _ (R n)).
Qed.

Theorem cost x : ground (work seed x) (overhead x) (Erase.cost x) (uses x).
Proof.
  induction x as [|q x ih].
  - change (ground seed 0 (Erase.active 0) 1). unfold ground. lia.
  - exact (@block_ok 0 q _ _ _ _ ih).
Qed.
End Affine.

Theorem affine x seed : work seed x=overhead x+seed*uses x.
Proof. exact (proj1 (@cost seed x)). Qed.

Theorem batches x : Inline.batches x=overhead x+uses x.
Proof. pose proof (@affine x 1) as eq. now rewrite Nat.mul_1_l in eq. Qed.

Theorem price x : Inline.batches x+2=Eval.depth x+save x.
Proof.
  unfold save,Eval.depth. rewrite batches. pose proof (proj2 (@cost 0 x)) as data.
  destruct (Erase.cost x);lia.
Qed.

Theorem inline G x p : Arrows.typed (DLeafSimple.compatible bit) G p b ->
  Compute.need G (PairCert.inline b op Iter.pass (top x) p)=Eval.depth x+save x.
Proof. intro arg. rewrite (proj1 (@Inline.inline G x p arg)),<-price. lia. Qed.

Theorem silent x : uses x=0 -> save x=0.
Proof.
  unfold save,Eval.depth. rewrite batches. pose proof (proj2 (@cost 0 x)) as data.
  destruct (Erase.cost x);lia.
Qed.

Theorem bounds x : 1<=uses x ->
  uses x-1<=save x /\ save x<=(uses x-1)*(Eval.depth x-3).
Proof.
  unfold save,Eval.depth. rewrite batches. pose proof (proj2 (@cost 0 x)) as data.
  destruct (Erase.cost x);nia.
Qed.

Theorem equal x : save x=0 <-> uses x<=1.
Proof.
  destruct (Nat.eq_dec (uses x) 0) as [eq|ne].
  - rewrite (@silent x eq). lia.
  - pose proof (@bounds x ltac:(lia)). nia.
Qed.

Print Assumptions tick_ok.
Print Assumptions repeat_ok.
Print Assumptions numeral.
Print Assumptions block_ok.
Print Assumptions cost.
Print Assumptions affine.
Print Assumptions batches.
Print Assumptions price.
Print Assumptions inline.
Print Assumptions silent.
Print Assumptions bounds.
Print Assumptions equal.
