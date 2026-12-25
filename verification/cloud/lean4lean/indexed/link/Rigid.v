(** Equality forces a unique visible call pattern. For positive
    arity each saturated row above the first repeats the immediately
    preceding one. No claim of uniqueness of types or binder syntax. *)
From Stdlib Require Import List Arith NArith Lia.
From LeanPort Require Import Syntax Declarations.
From Front Require Import HeadScan HeadDecide.
From Bridge Require Import CostTable Double.
From Bridge Require Chronology RankPaths.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma unique env x y :
  0<Chronology.stamp env x -> Chronology.stamp env x=Chronology.stamp env y -> x=y.
Proof.
  induction env as [|d env ih];[cbn [Chronology.stamp];lia|].
  cbn [Chronology.stamp]. destruct (name_eqb x (decl_name d)) eqn:a,
    (name_eqb y (decl_name d)) eqn:b.
  - apply name_eqb_eq in a,b. congruence.
  - pose proof (Chronology.range env y). lia.
  - pose proof (Chronology.range env x). lia.
  - apply ih.
Qed.

Lemma strict k n : 0<k -> (peak k n<peak k (S n))%N.
Proof. intro pos. change (peak k n<N.succ (N.of_nat k * peak k n))%N. nia. Qed.

Lemma all_max ds w k n :
  (forall x,In x w -> (fst (lookup ds x)<=peak k n)%N) ->
  fst (plan ds w)=(N.of_nat (length w)*peak k n)%N ->
  forall x,In x w -> fst (lookup ds x)=peak k n.
Proof.
  induction w as [|x t ih];[intros _ _ y []|].
  intro bounds. pose proof (bounds x (or_introl eq_refl)) as head.
  assert (sub:forall y,In y t -> (fst (lookup ds y)<=peak k n)%N).
  { intros y m. apply bounds. now right. }
  specialize (ih sub). pose proof (@Double.word ds t k n sub) as rest.
  cbn [plan length]. rewrite Nat2N.inj_succ,N.mul_succ_l.
  destruct (lookup ds x) as [a [|z r]] eqn:hit;destruct (plan ds t) as [b s];
    cbn [fst] in *;intros eq y [<-|mem];first [rewrite hit;cbn [fst];lia|apply ih;auto;lia].
Qed.

Lemma homogeneous (w:list name) y :
  (forall x,In x w -> x=y) -> w=repeat y (length w).
Proof.
  induction w as [|x w ih];[reflexivity|]. intro same. cbn [length repeat].
  rewrite (same x (or_introl eq_refl)). f_equal. apply ih. intros z m. apply same. now right.
Qed.

Fixpoint ladder_at env k n x :=
  Chronology.stamp env x=S n /\
  match n with
  | 0=>read env x=Some (Forward [])
  | S m=>exists y,read env x=Some (Forward (repeat y k)) /\ ladder_at env k m y
  end.

Section Shape.
Variables (env:environment) (k:nat).
Hypotheses (ord:Chronology.ordered env) (width:arity env k) (pos:0<k).
Local Abbreviation price x := (fst (lookup (table env) x)).

Lemma level n x : Chronology.stamp env x<=S n ->
  price x=peak k (S n) -> Chronology.stamp env x=S n.
Proof.
  intros le hit. destruct (Nat.eq_dec (Chronology.stamp env x) (S n));[assumption|].
  pose proof (@limit env k (decreases ord) width n x ltac:(lia)) as bound.
  pose proof (@strict k n pos). lia.
Qed.

Lemma repeat_only n u :
  (forall x,In x u -> Chronology.stamp env x<=S n) ->
  fst (plan (table env) u)=(N.of_nat k * peak k (S n))%N ->
  length u<=k ->
  exists y,u=repeat y k /\ Chronology.stamp env y=S n /\ price y=peak k (S n).
Proof.
  intros small eq len.
  assert (bounded:forall x,In x u -> (price x<=peak k (S n))%N).
  { intros x m. apply (@limit env k (decreases ord) width);now apply small. }
  pose proof (@Double.word (table env) u k (S n) bounded) as tot.
  assert (full:length u=k).
  { pose proof (@strict k n pos). nia. }
  rewrite <-full in eq at 1.
  pose proof (@all_max (table env) u k (S n) bounded eq) as sat.
  assert (st:forall x,In x u -> Chronology.stamp env x=S n).
  { intros x m. apply level;auto. }
  destruct u as [|y u];[cbn in full;lia|].
  exists y. split.
  - rewrite <-full. assert (hom:forall x,In x (y::u) -> x=y).
    { intros x m. apply (@unique env x y);rewrite (st _ m);[lia|symmetry;apply st;now left]. }
    now apply homogeneous.
  - split;[apply st|apply sat];now left.
Qed.

Theorem forced n x : Chronology.stamp env x<=S n ->
  price x=peak k (S n) -> ladder_at env k n x.
Proof.
  induction n as [|n ih] in x|-*;intros bound eq;
    pose proof (@level _ x bound eq) as stamp;split;[exact stamp| |exact stamp|].
  - rewrite (first env x (decreases ord x)) in eq.
    pose proof (@strict k 0 pos) as gt.
    destruct (read env x) as [[| |u]|] eqn:hit;
      try (change (0%N=peak k (S 0)) in eq;lia).
    destruct u as [|y t];[reflexivity|].
    destruct (@Chronology.forwarding env ord x _ hit y (or_introl eq_refl)) as [less old].
    apply Chronology.positive in old. lia.
  - rewrite (first env x (decreases ord x)) in eq.
    pose proof (@strict k (S n) pos) as gt.
    destruct (read env x) as [[| |u]|] eqn:hit;
      try (change (0%N=peak k (S (S n))) in eq;lia).
    change (N.succ (fst (plan (table env) u))=N.succ (N.of_nat k * peak k (S n))) in eq.
    apply N.succ_inj in eq.
    assert (small:forall y,In y u -> Chronology.stamp env y<=S n).
    { intros y m. pose proof (@decreases env ord x u hit y m). lia. }
    destruct (@repeat_only n u small eq (@width x u hit)) as (y & -> & prev & max).
    exists y. split;[reflexivity|apply ih;[lia|exact max]].
Qed.

Theorem attained n x : ladder_at env k n x ->
  lookup (table env) x=(peak k (S n),[]).
Proof.
  induction n as [|n ih] in x|-*;intros [_ form];rewrite (first env x (decreases ord x)).
  - rewrite form. cbn [charge plan bump fst snd peak]. now rewrite N.mul_0_r.
  - destruct form as (y & hit & prev). rewrite hit. unfold charge.
    rewrite (@copies _ _ _ (ih y prev) k). reflexivity.
Qed.

Theorem iff_max n x : length env=S n ->
  (price x=peak k (S n) <-> ladder_at env k n x).
Proof.
  intro size. split.
  - apply forced. rewrite <-size. apply Chronology.range.
  - intro form. rewrite (@attained n x form). reflexivity.
Qed.
End Shape.

Lemma single ds x : plan ds [x]=lookup ds x.
Proof.
  cbn [plan]. destruct (lookup ds x) as [a [|y u]].
  - now rewrite N.add_0_r.
  - now rewrite app_nil_r.
Qed.

Theorem extremal env k n x ds r : Chronology.ordered env -> arity env k ->
  0<k -> length env=S n -> decide env [x]=Some (ds,r) ->
  (N.of_nat (length ds)=peak k (S n) <-> ladder_at env k n x /\ r=[]).
Proof.
  intros ord fan pos size hit.
  pose proof (@CostTable.exact env [x] ds r ord hit) as cost.
  rewrite single in cost.
  pose proof (@iff_max env k ord fan pos n x size) as iff.
  rewrite cost in iff. cbn [fst] in iff. split.
  - intro eq. apply iff in eq. split;[assumption|].
    rewrite (@attained env k ord n x eq) in cost. now injection cost.
  - intros [form _]. now apply iff.
Qed.

Print Assumptions unique.
Print Assumptions strict.
Print Assumptions all_max.
Print Assumptions homogeneous.
Print Assumptions level.
Print Assumptions repeat_only.
Print Assumptions forced.
Print Assumptions attained.
Print Assumptions iff_max.
Print Assumptions single.
Print Assumptions extremal.
