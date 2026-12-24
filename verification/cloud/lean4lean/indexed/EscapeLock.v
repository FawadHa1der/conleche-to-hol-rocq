(** A fresh price can be fixed on the first query to enable a feature.
    All prices are realized by one level at the end. Every prefix has
    a low first observation, including a prefix shared with a second
    input whose later queries may be completely different. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel HiddenModel HiddenCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition prefix {A:Type} (p xs:list A) := exists q, xs=p++q.

Lemma inside {A:Type} (p xs:list A) : prefix p xs -> incl p xs.
Proof. intros [q ->] x m. apply in_app_iff. auto. Qed.

Section Prices.
Variables (fire:nat -> list nat -> bool) (signal:list nat -> nat)
  (world:(nat->nat) -> VLevel).
Hypothesis local_price : forall p q xs,
  (forall j, fire j xs=true -> p j=q j) -> val xs (world p)=val xs (world q).

Lemma lock n (a:machine n) (seen:nat -> bool) (old:nat->nat) : exists p,
  (forall j, seen j=true -> p j=old j) /\
  forall j, seen j=false -> forall qs, prefix qs (transcript a (world p)) ->
    forall ys, In ys qs -> fire j ys=true ->
    exists xs, In xs qs /\ fire j xs=true /\ signal xs<=p j.
Proof.
  revert seen old. induction a as [b|n x next ih];intros seen old.
  - exists old. split;[auto|]. intros j free qs pre y m. apply (inside pre) in m. contradiction.
  - set (paid:=fun j=>seen j || fire j x).
    set (now_price:=fun j=>if seen j then old j else signal x).
    destruct (ih (val x (world now_price)) paid now_price) as (p & fixed & later).
    assert (same : val x (world p)=val x (world now_price)).
    { apply local_price. intros j lit. apply fixed. unfold paid. rewrite lit,orb_true_r. reflexivity. }

    exists p. split.
    + intros j prior. rewrite fixed by (unfold paid;now rewrite prior).
      unfold now_price. now rewrite prior.
    + intros j free [|w qs] pre y m on;[contradiction|].
      destruct pre as [q path]. cbn [transcript app] in path. rewrite same in path.
      injection path as <- path.
      destruct (fire j x) eqn:lit.
      * exists x. split;[now left|]. split;[assumption|].
        rewrite fixed by (unfold paid;now rewrite lit,orb_true_r).
        unfold now_price. now rewrite free.
      * destruct m as [<-|m];[congruence|].
        destruct (later j ltac:(unfold paid;now rewrite free,lit)
          qs (ex_intro _ q path) y m on) as (w & present & ok).
        exists w. split;[now right|assumption].
Qed.
End Prices.

Lemma fork n (a:machine n) q r :
  transcript a q=transcript a r \/
  exists xs y, prefix xs (transcript a q) /\ prefix xs (transcript a r) /\
    In y xs /\ val y q<>val y r.
Proof.
  induction a as [b|n x next ih];cbn [transcript];[auto|].
  destruct (Nat.eq_dec (val x q) (val x r)) as [same|diff].
  - rewrite same. destruct (ih (val x r)) as [eq|(xs & y & [l el] & [s es] & m & ne)].
    + now left;f_equal.
    + right. exists (x::xs), y. split;[exists l;cbn;now rewrite el|].
      split;[exists s;cbn;now rewrite es|]. split;[now right|assumption].
  - right. exists [x], x. split;[eexists;reflexivity|].
    split;[eexists;reflexivity|]. auto using in_eq.
Qed.

Print Assumptions lock.
Print Assumptions fork.
