(** Arbitrary chains of monomorphic global declarations over a local
    arrow program. Edges are written from the outermost call inward.
    Consumption of the argument proceeds from the inside out. *)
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

Record edge := link { key:name; dom:Arrows.tree; cod:Arrows.tree }.

Definition found env e := exists s v,
  find_decl (key e) env=Some (entry s (key e) [] (paint (arr (dom e) (cod e))) v).

Fixpoint term es t :=
  match es with
  | [] => body t
  | e::rest => EApp (ReferenceInfer.ref (key e)) (term rest t)
  end.
Fixpoint readback es t :=
  match es with
  | [] => labelled B t
  | e::rest => VApp (VConst (key e) []) (readback rest t)
  end.
Fixpoint cost es G t :=
  match es with
  | [] => analyze G t
  | e::rest => supplied (dom e) (cod e) (cost rest G t)
  end.

Lemma ordinary es t : is_eager_reduce_argument (term es t)=false.
Proof. destruct es;[apply AtomView.eager|reflexivity]. Qed.

(** A single global application does not decrement the internal
    inference budget of its argument. Its domain comparison is charged
    only if argument inference succeeded. *)
Lemma use env n g a b es t x :
  BottomInfer.step env n g (term es t)=answer n x ->
  BottomInfer.use env n g (paint (arr a b)) (term es t)=answer n (supplied a b x).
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

Lemma step es G t n : Forall (found env) es ->
  BottomInfer.step env n (ctx G) (term es t)=answer n (cost es G t).
Proof.
  induction 1 as [|e es [s [v hit]] all ih];[apply BottomInfer.cost|].
  change ((ty <- BottomInfer.step env n (ctx G) (ReferenceInfer.ref (key e)) ;;
    BottomInfer.use env n (ctx G) ty (term es t)) = answer n (supplied (dom e) (cod e) (cost es G t))).
  unfold BottomInfer.step at 1. rewrite (@ReferenceInfer.lookup env _ s _ v n _ true hit).
  cbn [Syntax.bind]. now apply use.
Qed.

Theorem inference es G t f : Forall (found env) es ->
  infer f env [] (ctx G) (term es t) =
  if S (fst (cost es G t))<=?f then outcome (snd (cost es G t)) else Decline OutOfFuel.
Proof.
  intro all. destruct f as [|n];[reflexivity|exact (@step es G t n all)].
Qed.

Theorem checking es G t c f : Forall (found env) es ->
  check f env [] (ctx G) (term es t) (paint c) =
  if BottomCheck.price (cost es G t) c <=? f then BottomCheck.decision (cost es G t) c
  else Decline OutOfFuel.
Proof.
  intro all. unfold check. rewrite BottomCheck.sort,inference by assumption.
  destruct (cost es G t) as [k [x|e]];unfold BottomCheck.price,BottomCheck.decision;cbn [fst snd].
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
