(** Commute a let contraction with substitution for the surrounding
    lambda binder. All expressions may contain loose indices. *)
From Stdlib Require Import Arith Bool Lia.
From LeanPort Require Import Syntax.
From Bridge Require Chronology.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma bump a k e : forall j, lift a (k+j) (lift k j e)=lift (a+k) j e.
Proof.
  induction e;intro j;cbn [lift];try reflexivity.
  - destruct (Nat.leb_spec j n);cbn [lift];match goal with |- context[k+j <=? ?z]=>destruct (Nat.leb_spec (k+j) z) end;f_equal;lia.
  - f_equal;auto.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe2.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe2.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe3.
  - now f_equal.
  - now f_equal.
Qed.

Definition up k x := match k with 0=>x | S _=>lift k 0 x end.
Lemma lifted k x : up k x=lift k 0 x.
Proof. destruct k;[symmetry;apply lift_zero|reflexivity]. Qed.

Lemma shift a x e : forall j,
  subst (a+j) x (lift a j e)=lift a j (subst j x e).
Proof.
  induction e;intro j;cbn [lift subst];try reflexivity.
  - destruct (Nat.eqb_spec n j) as [->|neq].
    + rewrite Nat.leb_refl. cbn [subst]. rewrite Nat.eqb_refl.
      change (up (a+j) x=lift a j (up j x)).
      rewrite !lifted. replace j with (j+0) at 2 by lia. symmetry. apply bump.
    + destruct (Nat.leb_spec j n);cbn [subst];
        match goal with |- context[?z =? a+j]=>destruct (Nat.eqb_spec z (a+j)) end;try lia;
        destruct (Nat.ltb_spec j n);cbn [lift];
        match goal with |- context[a+j <? ?z]=>destruct (Nat.ltb_spec (a+j) z) end;match goal with |- context[j <=? ?z]=>destruct (Nat.leb_spec j z) end;f_equal;lia.
  - f_equal;auto.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe2.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe2.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe3.
  - now f_equal.
  - now f_equal.
Qed.

Lemma remove a x e : forall j,
  subst (a+j) x (lift (S a) j e)=lift a j e.
Proof.
  induction e;intro j;cbn [lift subst];try reflexivity.
  - destruct (Nat.leb_spec j n);cbn [subst];
      match goal with |- context[?z =? a+j]=>destruct (Nat.eqb_spec z (a+j)) end;try lia;
      match goal with |- context[a+j <? ?z]=>destruct (Nat.ltb_spec (a+j) z) end;f_equal;lia.
  - f_equal;auto.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe2.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe2.
  - f_equal;auto. rewrite <-Nat.add_succ_r. apply IHe3.
  - now f_equal.
  - now f_equal.
Qed.

Theorem exchange x v b : forall i,
  subst i x (subst i v b)=subst i (subst 0 x v) (subst (S i) x b).
Proof.
  induction b;intro i;cbn [subst];try reflexivity;try solve [f_equal;auto].
  destruct (Nat.eqb_spec n i) as [->|ne].
  - rewrite (proj2 (Nat.eqb_neq i (S i)) ltac:(lia)),(proj2 (Nat.ltb_ge (S i) i) ltac:(lia)).
    cbn [subst]. rewrite Nat.eqb_refl.
    change (subst i x (up i v)=up i (subst 0 x v)).
    rewrite !lifted. pose proof (shift i x v 0) as eq. now rewrite Nat.add_0_r in eq.
  - destruct (Nat.eqb_spec n (S i)) as [->|ne'].
    + rewrite (proj2 (Nat.ltb_lt i (S i)) (Nat.lt_succ_diag_r i)). change (subst i x (EBVar i)=subst i (subst 0 x v) (lift (S i) 0 x)).
      cbn [subst]. rewrite Nat.eqb_refl.
      change (up i x=subst i (subst 0 x v) (lift (S i) 0 x)).
      rewrite lifted. pose proof (remove i (subst 0 x v) x 0) as eq. now rewrite Nat.add_0_r in eq.
    + destruct (Nat.ltb_spec i n),(Nat.ltb_spec (S i) n);try lia;cbn [subst];
        repeat match goal with
        | |- context[?a =? ?b]=>destruct (Nat.eqb_spec a b);try lia
        | |- context[?a <? ?b]=>destruct (Nat.ltb_spec a b);try lia
        end;reflexivity.
Qed.

Lemma lift_uses P x a : forall j,Chronology.uses P x -> Chronology.uses P (lift a j x).
Proof.
  induction x;intro j;cbn [Chronology.uses lift];intuition auto.
Qed.

Lemma replace_uses P v x : Chronology.uses P v ->
  forall i,Chronology.uses P x -> Chronology.uses P (subst i v x).
Proof.
  intro val. induction x;intro i;cbn [Chronology.uses subst];try solve [intuition auto].
  destruct (n=?i);[destruct i;[auto|intro;now apply lift_uses]|trivial].
Qed.

Print Assumptions bump.
Print Assumptions lifted.
Print Assumptions shift.
Print Assumptions remove.
Print Assumptions exchange.
Print Assumptions lift_uses.
Print Assumptions replace_uses.
