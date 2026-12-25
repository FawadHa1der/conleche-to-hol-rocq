(** Cost of exposing a named application. An arbitrary higher-order
    term receiving two nontrivial operands cannot expose it in one
    batch. One-sided erasure is the exceptional one-batch case. *)
From Stdlib Require Import Arith Lia.
From Grove Require Import Forest Measure.
From Grove Require Erase Admit Eval.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition time s:=match s with Erase.silent n | Erase.active n=>n end.
Fixpoint floor n d : space Erase.stage n -> Prop :=
  match n return space Erase.stage n -> Prop with
  | 0=>fun s=>d<=time s
  | S k=>fun (q:space Erase.stage (S k))=>forall y,floor k d (q y)
  end.
Local Abbreviation run n := (@meaning Erase.stage Erase.bump Erase.scale n).
Local Abbreviation up n := (@tick Erase.stage Erase.bump n).

Lemma tick n d s : floor n d s -> floor n (S d) (up n s).
Proof.
  induction n as [|n ih] in s|-*.
  - destruct s;cbn [floor Measure.tick Erase.bump time];lia.
  - intros ok y. exact (ih _ (ok y)).
Qed.
Lemma first n s : floor n 1 (up n s).
Proof.
  induction n as [|n ih] in s|-*.
  - destruct s;cbn [floor Measure.tick Erase.bump time];lia.
  - intro y. exact (ih _).
Qed.

Lemma nonzero n q : floor (S n) 1 (run n q).
Proof.
  induction q as [r|l ih r _] in n|-*.
  - destruct n as [|n].
    + intros [h|h];destruct r;cbn [floor meaning church Erase.scale time];lia.
    + intros d x. apply first.
  - exact (ih (S n) _).
Qed.

Lemma two n q (u:space Erase.stage (S n)) (v:space Erase.stage n) :
  floor (S n) 1 u -> floor n 1 v -> floor n 2 (run (S n) q u v).
Proof.
  induction q as [r|l ih r _] in n,u,v|-*;intros a b.
  - apply (@tick n 1 (repeat_fn r u v)). destruct r;[assumption|apply a].
  - exact (ih (S n) _ u (nonzero (S n) r) a v).
Qed.

Lemma positive q x : 1<=time (Erase.cost (Forest.push q x)).
Proof. exact (@nonzero 0 q (Erase.cost x)). Qed.

Lemma zero x : time (Erase.cost x)=0 -> x=base.
Proof. destruct x as [|q x];[reflexivity|]. pose proof (positive q x). lia. Qed.

Lemma single l r s : 1<value (join l r) -> 2<=time (run 0 (join l r) s).
Proof.
  destruct l as [[|n]|u v];intro big.
  - cbn [value Nat.pow] in big. lia.
  - exact (@tick 0 1 (repeat_fn (S n) (run 0 r) s) (@nonzero 0 r _)).
  - exact (@two 1 u _ _ (nonzero 1 v) (nonzero 0 r) s).
Qed.

Lemma live q x h : Erase.cost (Forest.push q x)=Erase.active h ->
  h=1 -> 1<uses (Forest.push q x) -> Admit.peak (Forest.push q x)=0.
Proof.
  intros eq -> many. destruct q as [r|l r].
  - change (Erase.scale r (Erase.cost x)=Erase.active 1) in eq.
    destruct r as [|r];[discriminate|].
    assert (premise:time (Erase.cost x)=0).
    { destruct (Erase.cost x) as [d|d];[discriminate|]. injection eq as <-. reflexivity. }
    now rewrite (zero x premise).
  - destruct l as [[|i]|u v].
    + change (Erase.bump (Erase.cost x)=Erase.active 1) in eq.
      assert (premise:time (Erase.cost x)=0).
      { destruct (Erase.cost x) as [d|d];[discriminate|]. injection eq as <-. reflexivity. }
      rewrite (zero x premise) in many. cbn [uses value Nat.pow] in many. lia.
    + pose proof (@tick 0 1 (repeat_fn (S i) (run 0 r) (Erase.cost x)) (@nonzero 0 r _)) as bad.
      change (2<=time (Erase.cost (Forest.push (join (num (S i)) r) x))) in bad.
      rewrite eq in bad. cbn [time] in bad. lia.
    + pose proof (@two 1 u _ _ (nonzero 1 v) (nonzero 0 r) (Erase.cost x)) as bad.
      change (2<=time (Erase.cost (Forest.push (join (join u v) r) x))) in bad.
      rewrite eq in bad. cbn [time] in bad. lia.
Qed.

Print Assumptions tick.
Print Assumptions first.
Print Assumptions nonzero.
Print Assumptions two.
Print Assumptions positive.
Print Assumptions zero.
Print Assumptions single.
Print Assumptions live.
