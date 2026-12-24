(** Exact inference and checking with named seeds and operator aliases.
    Inference stops at each visible header, even when the stored body
    would trigger a native reduction or fail its own check. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SpineInfer SeedGraph.

Fixpoint cost (z:SeedGraph.source) G : sample :=
  match z with
  | seed t => analyze G t
  | named _ _ T _ => (0,returns T)
  | call r u => supplied (dom (signature r)) (cod (signature r)) (cost u G)
  end.

Lemma ordinary z : is_eager_reduce_argument (raw_term z)=false.
Proof. destruct z;[apply AtomView.eager|reflexivity|reflexivity]. Qed.

(** A single global application does not decrement the internal
    inference budget of its argument. Its domain comparison is charged
    only if argument inference succeeded. *)
Lemma use env n g a b z x :
  BottomInfer.step env n g (raw_term z)=answer n x ->
  BottomInfer.use env n g (paint (arr a b)) (raw_term z)=answer n (supplied a b x).
Proof.
  intro arg. destruct n as [|n].
  - destruct x as [k [v|e]];unfold answer,supplied;cbn [fst snd];
      match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end;
      reflexivity.
  - unfold BottomInfer.use. cbn [paint]. rewrite CrossBase.whnf_pi. cbn [Syntax.bind].
    rewrite arg. unfold application_type_defeq. rewrite ordinary.
    destruct x as [k [v|e]];unfold answer,supplied;cbn [fst snd].
    + destruct (Nat.leb_spec k (S n)) as [le|past].
      * cbn [outcome Syntax.bind]. unfold instantiate. rewrite BottomView.subst.
        pose proof (BottomCompare.compare env a v (S n) g) as cmp.
        unfold BottomCompare.conv in cmp. rewrite cmp.
        destruct (Nat.leb_spec (BottomCompare.bill a v) (S n)),
          (Nat.leb_spec (Nat.max 1 (Nat.max k (BottomCompare.bill a v))) (S n));
          try lia;destruct (BottomCompare.same a v);reflexivity.
      * match goal with |- context[?a <=? ?b] => rewrite (proj2 (Nat.leb_gt a b) ltac:(lia)) end.
        reflexivity.
    + destruct (Nat.leb_spec k (S n)),(Nat.leb_spec (Nat.max 1 k) (S n));try lia;reflexivity.
Qed.

Section Execution.
Variable env:environment.

Lemma step z G n k : linked env k z ->
  BottomInfer.step env n (ctx G) (raw_term z)=answer n (cost z G).
Proof.
  induction z as [t|m s T u ih|r u ih];intro ok.
  - apply BottomInfer.cost.
  - destruct ok as [hit _]. change
      (BottomInfer.step env n (ctx G) (ReferenceInfer.ref m)=answer n (0,returns T)).
    unfold BottomInfer.step. rewrite (@ReferenceInfer.lookup env m s _ _ n _ true hit).
    reflexivity.
  - destruct ok as [ins rest]. apply found_head in ins.
    change ((ty <- BottomInfer.step env n (ctx G) (ReferenceInfer.ref (label r)) ;;
      BottomInfer.use env n (ctx G) ty (raw_term u)) =
      answer n (supplied (dom (signature r)) (cod (signature r)) (cost u G))).
    unfold BottomInfer.step at 1. rewrite (@ReferenceInfer.lookup env _ _ _ _ n _ true ins).
    cbn [Syntax.bind]. apply use. exact (ih rest).
Qed.

Theorem inference z G f k : linked env k z ->
  infer f env [] (ctx G) (raw_term z) =
  if S (fst (cost z G))<=?f then outcome (snd (cost z G)) else Decline OutOfFuel.
Proof.
  intro all. destruct f as [|n];[reflexivity|exact (@step z G n k all)].
Qed.

Theorem checking z G c f depth : linked env depth z ->
  check f env [] (ctx G) (raw_term z) (paint c) =
  if BottomCheck.price (cost z G) c <=? f then BottomCheck.decision (cost z G) c
  else Decline OutOfFuel.
Proof.
  intro all. unfold check. rewrite BottomCheck.sort,(@inference z G f depth all).
  destruct (cost z G) as [k [x|e]];unfold BottomCheck.price,BottomCheck.decision;cbn [fst snd].
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 (BottomCompare.bill x c))) f);
      try lia;try reflexivity;cbn [outcome Syntax.bind];rewrite BottomCheck.conversion;
      destruct (Nat.leb_spec (BottomCompare.bill x c) f);try lia;reflexivity.
  - destruct (Nat.leb_spec 2 f),(Nat.leb_spec (S k) f),
      (Nat.leb_spec (Nat.max (S k) (Nat.max 2 0)) f);try lia;reflexivity.
Qed.
End Execution.

Print Assumptions ordinary.
Print Assumptions use.
Print Assumptions step.
Print Assumptions inference.
Print Assumptions checking.
