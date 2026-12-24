(** Exact costs with an explicit expected type, including the sort test. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross BottomCompare.
From Joint Require Import AtomCost.
From Joint Require Import BottomCost.
From Joint Require BottomInfer.

Section Ambient.
Variable env : environment.

Lemma header a f g :
  infer f env [] g (paint a) =
    if 2 <=? f then Accept (ESort (BottomLevel.rank a)) else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]];[reflexivity|apply starved|].
  exact (@BottomView.sorted env a n true g).
Qed.

Lemma sort a f g :
  sort_of (checker f env []) g (paint a) =
    if 2 <=? f then Accept (BottomLevel.rank a) else Decline OutOfFuel.
Proof.
  unfold sort_of. change (infer_method (checker f env []) g (paint a))
    with (infer f env [] g (paint a)).
  rewrite header. destruct f as [|[|n]];[reflexivity|reflexivity|].
  cbn [Nat.leb Syntax.bind]. now rewrite CrossBase.whnf_sort by apply BottomLevel.checked.
Qed.

Lemma conversion g a b f :
  defeq f env [] g (paint a) (paint b) =
  if BottomCompare.bill a b <=? f then Accept (BottomCompare.same a b)
  else Decline OutOfFuel.
Proof.
  rewrite <-(BottomCompare.compare env a b f g). destruct f as [|n];[reflexivity|].
  unfold defeq. now rewrite !supported.
Qed.

End Ambient.

Definition price (s:sample) a := Nat.max (S (fst s))
  (Nat.max 2 (match snd s with
              | returns b => BottomCompare.bill b a
              | fails _ => 0
              end)).

Definition decision (s:sample) a :=
  match snd s with
  | returns b => require (BottomCompare.same b a) TypeMismatch
  | fails e => Reject e
  end.

Theorem public env G t a f :
  check f env [] (ctx G) (body t) (paint a) =
  if price (analyze G t) a <=? f then decision (analyze G t) a else Decline OutOfFuel.
Proof.
  unfold check. rewrite sort,BottomInfer.public.
  destruct (analyze G t) as [k [b|e]];unfold price,decision;cbn [fst snd].
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 (BottomCompare.bill b a))) f);
      try lia;try reflexivity;cbn [outcome Syntax.bind];rewrite conversion;
      destruct (Nat.leb_spec (BottomCompare.bill b a) f);try lia;reflexivity.
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 0)) f);try lia;reflexivity.
Qed.

Lemma success G t a :
  decision (analyze G t) a=Accept tt <->
  DLeafDecide.synth bit G t=Some (classify bit a).
Proof.
  rewrite <-BottomCost.source. destruct (analyze G t) as [k [b|e]];
    cbn [decision meaning fst snd];[|split;discriminate].
  unfold require.
  destruct (BottomCompare.same b a) eqn:test.
  - apply BottomCompare.agrees in test. now rewrite test.
  - split;[discriminate|]. intro eq. injection eq as eq.
    apply BottomCompare.agrees in eq. congruence.
Qed.

Theorem accepted env G t a f :
  check f env [] (ctx G) (body t) (paint a)=Accept tt <->
  price (analyze G t) a <= f /\ DLeafDecide.synth bit G t=Some (classify bit a).
Proof.
  rewrite public,<-success. destruct (Nat.leb_spec (price (analyze G t) a) f);
    [tauto|split;[discriminate|intros [bad _];lia]].
Qed.

Print Assumptions header.
Print Assumptions sort.
Print Assumptions conversion.
Print Assumptions public.
Print Assumptions success.
Print Assumptions accepted.
