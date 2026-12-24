(** Check an arbitrary open program against a separately chosen
    arrow tree. Rejection inside the body bypasses the last comparison. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows.
From Joint Require ShapeCompare ShapeCrossMiss ShapeFrontSort MotiveUnder CrossBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import AtomView.
From Joint Require AtomMiss.
From Joint Require AtomCompare.
From Joint Require Import AtomCost.
From Joint Require Import AtomInfer PrefixMatchBridge PrefixMatchStream LabelledProgram
  CallReader PrefixMatchAlias MotiveDeclHistory.
From Joint Require GateAdmit ShapeLevel MotiveDeclOpaque.

Section Labels.
Variable bit : nat -> bool.

Lemma header a f g :
  infer f ds [] g (paint bit a) =
    if 2 <=? f then Accept (ESort (univ (shape a))) else Decline OutOfFuel.
Proof.
  destruct f as [|[|n]];[reflexivity|apply starved|].
  exact (@AtomView.sorted bit a n true g).
Qed.

Lemma sort a f g :
  sort_of (checker f ds []) g (paint bit a) =
    if 2 <=? f then Accept (univ (shape a)) else Decline OutOfFuel.
Proof.
  unfold sort_of. change (infer_method (checker f ds []) g (paint bit a))
    with (infer f ds [] g (paint bit a)).
  rewrite header. destruct f as [|[|n]];[reflexivity|reflexivity|].
  cbn [Nat.leb Syntax.bind]. now rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked.
Qed.

Lemma supported a : core_supported ds (paint bit a)=true.
Proof.
  induction a as [i|a ia b ib];[cbn [paint];destruct (bit i);reflexivity|].
  cbn [paint core_supported]. now rewrite ia,ib.
Qed.

Lemma conversion g a b f :
  defeq f ds [] g (paint bit a) (paint bit b) =
  if AtomCompare.bill bit a b <=? f then Accept (AtomCompare.same bit a b)
  else Decline OutOfFuel.
Proof.
  rewrite <-(AtomCompare.compare bit a b f g). destruct f as [|n];[reflexivity|].
  unfold defeq. now rewrite !supported.
Qed.

Definition price (s:sample) a := Nat.max (S (fst s))
  (Nat.max 2 (match snd s with
              | returns b => AtomCompare.bill bit b a
              | fails _ => 0
              end)).

Definition decision (s:sample) a :=
  match snd s with
  | returns b => require (AtomCompare.same bit b a) TypeMismatch
  | fails e => Reject e
  end.

Theorem public G t a f :
  check f ds [] (context_of bit G) (emit (label_type bit) t) (paint bit a) =
  if price (analyze bit G t) a <=? f then decision (analyze bit G t) a else Decline OutOfFuel.
Proof.
  unfold check. rewrite sort,AtomInfer.public.
  destruct (analyze bit G t) as [k [b|e]];unfold price,decision;cbn [fst snd].
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 (AtomCompare.bill bit b a))) f);
      try lia;try reflexivity;cbn [outcome Syntax.bind];rewrite conversion;
      destruct (Nat.leb_spec (AtomCompare.bill bit b a) f);try lia;reflexivity.
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 0)) f);try lia;reflexivity.
Qed.

Lemma success G t a :
  decision (analyze bit G t) a=Accept tt <->
  DLeafDecide.synth bit G t=Some (classify bit a).
Proof.
  rewrite <-AtomCost.source. destruct (analyze bit G t) as [k [b|e]];
    cbn [decision meaning fst snd];[|split;discriminate].
  unfold require.
  destruct (AtomCompare.same bit b a) eqn:test.
  - apply AtomCompare.agrees in test. now rewrite test.
  - split;[discriminate|]. intro eq. injection eq as eq.
    apply AtomCompare.agrees in eq. congruence.
Qed.

Theorem accepted G t a f :
  check f ds [] (context_of bit G) (emit (label_type bit) t) (paint bit a)=Accept tt <->
  price (analyze bit G t) a <= f /\ DLeafDecide.synth bit G t=Some (classify bit a).
Proof.
  rewrite public,<-success. destruct (Nat.leb_spec (price (analyze bit G t) a) f);
    [tauto|split;[discriminate|intros [bad _];lia]].
Qed.

End Labels.

Print Assumptions header.
Print Assumptions sort.
Print Assumptions supported.
Print Assumptions conversion.
Print Assumptions public.
Print Assumptions success.
Print Assumptions accepted.
