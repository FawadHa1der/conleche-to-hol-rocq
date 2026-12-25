(** A relation indexed by operator order. At order zero we choose
    a cost and an execution invariant. Higher orders must preserve
    that invariant when given any operator at the previous order. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker.
From Joint Require Import Arrows BottomView.
From Weave Require Prefix.
From Chord Require Action Growth Triple NumeralStep.
From Grove Require Import Forest Measure.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition before t s:=forall h xs z,
  Prefix.trace h (core_apps (body s) xs) z ->
  Prefix.trace (S h) (core_apps (body t) xs) z.

Lemma app t s u : before t s -> before (Arrows.app t u) (Arrows.app s u).
Proof. intros step h xs z. exact (step h (body u::xs) z). Qed.

Fixpoint fill (v:tm tree) x:=match x with
  | base=>v
  | push q y=>Arrows.app (compile 0 q) (fill v y)
  end.

Lemma original x : fill (var 0) x=term x.
Proof. induction x as [|q y ih];[reflexivity|]. cbn [fill term]. now rewrite ih. Qed.

Section Lift.
Variable T:Type.
Variable bump:T->T.
Variable scale:nat->T->T.
Variable R:tm tree->T->nat->Prop.
Variable low:nat.

Fixpoint realizes n : tm tree -> space T n -> nat -> Prop :=
  match n return tm tree -> space T n -> nat -> Prop with
  | 0=>R
  | S k=>fun (t:tm tree) (d:space T (S k)) (w:nat) =>
      forall u (e:space T k) v,realizes k u e v ->
      realizes k (Arrows.app t u) (d e) (effect k w v)
  end.

Hypothesis transfer:forall t s d w,before t s -> R s d w -> R t (bump d) w.
Hypothesis ground:forall a r,low<=r -> realizes 1 (Triple.num a r) (scale r) r.

Lemma wrap n t s d w : before t s -> realizes n s d w ->
  realizes n t (@tick T bump n d) w.
Proof.
  induction n as [|k ih] in t,s,d,w|-*;intros prior ok.
  - exact (@transfer _ _ _ _ prior ok).
  - intros u e v arg. exact (ih _ _ _ _ (@app t s u prior) (ok u e v arg)).
Qed.

Lemma iter n t d w y e v r : realizes (S n) t d w -> realizes n y e v ->
  realizes n (Triple.iter r t y) (repeat_fn r d e) (effect n (w^r) v).
Proof.
  intros op arg. induction r as [|r ih].
  - rewrite Nat.pow_0_r,once. exact arg.
  - replace (w^S r) with (w*w^r) by reflexivity. rewrite twice.
    exact (op _ _ _ ih).
Qed.

Theorem numeral n a r : low<=r -> realizes (S n) (Triple.num a r) (@church T bump scale n r) r.
Proof.
  intro pos. destruct n as [|k].
  - exact (@ground a r pos).
  - intros u e v arg y d w seed.
    apply (@wrap k _ (Triple.iter r u y) (repeat_fn r e d) _).
    + intros h xs z. exact (@NumeralStep.spine a r h u y z xs).
    + exact (@iter k u e v y d w r arg seed).
Qed.

Theorem block_ok n q : good low q ->
  realizes (S n) (compile n q) (@meaning T bump scale n q) (value q).
Proof.
  induction q as [r|l left r right] in n|-*.
  - exact (@numeral n (level n) r).
  - intros [lo ro]. exact (left (S n) lo _ _ _ (right n ro)).
Qed.

Theorem input_ok x v e : valid low x -> R v e 1 ->
  R (fill v x) (@height T bump scale e x) (uses x).
Proof.
  induction x as [|q y ih].
  - intros _ start. exact start.
  - intros [ok rest] seed. exact (@block_ok 0 q ok _ _ _ (ih rest seed)).
Qed.
End Lift.

Definition direct:=@height nat S (fun _=>S) 0.

Theorem positive x : valid 1 x -> Action.acts (term x) (direct x) (uses x).
Proof.
  intro pos. rewrite <-original.
  refine (@input_ok nat S (fun _=>S) Action.acts 1 _ _ x (var 0) 0 pos Action.variable).
  - intros t s d w prior ok. apply (@Action.wrap t s d w);[|assumption].
    intros y z. exact (prior d [body y] z).
  - exact (@Growth.numeral).
Qed.

Print Assumptions app.
Print Assumptions original.
Print Assumptions wrap.
Print Assumptions iter.
Print Assumptions numeral.
Print Assumptions block_ok.
Print Assumptions input_ok.
Print Assumptions positive.
