(** Same exact public results at every fuel, different typability,
    even with well-typed branch leaves and individually well-typed
    unpadded selectors. The bad selector has the other fibre. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTree SwitchImage SwitchTyping DecisionPaint DecisionCost
  DecisionTree DecisionActive DecisionTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import DecisionExamples DecisionTyping.
From Joint Require DecisionChurch SwitchControl.
From Joint Require Import NestedCore DecisionIndex.
Import DecisionChurch.

Definition leaf_program : tm Arrows.tree := Arrows.lam (Arrows.leaf 2) (var 0).
Definition arm := bundle (program_at leaf_program).
Definition compare b n := ask (wait n (choose b)) arm arm.
Definition hide b n := ask (choose true) arm (compare b n).
Definition run a := compile p a.

Lemma valid_compare b n : valid 0 (compare b n).
Proof.
  split;[exact (proj1 (DecisionExamples.scope b n))|].
  split;change (0 < 1);lia.
Qed.
Lemma valid_hide b n : valid 0 (hide b n).
Proof.
  split;[exact (proj1 (valid_compare true 0))|].
  exact (conj (proj1 (proj2 (valid_compare true 0))) (valid_compare b n)).
Qed.

Lemma leaf_cost :
  trace [] empty_context p arm 1 (emit p leaf_program) (emit p leaf_program).
Proof. apply static. intros [|k];reflexivity. Qed.

Theorem cost b n f :
  whnf f ds [] empty_context (run (compare b n)) = timed (3+n) f (emit p leaf_program).
Proof.
  refine (@DecisionTrace.exact_cost [] empty_context 0 p q DecisionExamples.context readable
    (compare b n) (3+n) _ (emit p leaf_program) _ (valid_compare b n) f).
  replace (3+n) with (2+Nat.max (S n) 1) by lia.
  eapply selected with (b:=b);[exact (ticks p b n)|destruct b;reflexivity|].
  destruct b;exact leaf_cost.
Qed.

Theorem hidden_cost b n f :
  whnf f ds [] empty_context (run (hide b n)) = timed 3 f (emit p leaf_program).
Proof.
  refine (@DecisionTrace.exact_cost [] empty_context 0 p q DecisionExamples.context readable
    (hide b n) 3 _ (emit p leaf_program) _ (valid_hide b n) f).
  exact (@selected [] empty_context p (choose true) arm (compare b n)
    (flag true) true 1 1 _ _ (ticks p true 0) eq_refl leaf_cost).
Qed.

Section Typing.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Definition good a := obligations E 0 [] [] 0 p q a.
Lemma leaf_type : good arm.
Proof. exact (SwitchControl.identity E 0 []). Qed.

Theorem typed b n : good (compare b n) <-> b = true.
Proof.
  split.
  - intro all. destruct (everywhere formed state all) as [ok _].
    destruct b;[reflexivity|]. exfalso.
    exact (ok _ (DecisionExamples.padded n (DecisionExamples.ballot false)) eq_refl).
  - intros ->. exact (conj (DecisionChurch.padded formed state n) (conj leaf_type leaf_type)).
Qed.

Theorem hidden b n : good (hide b n) <-> b = true.
Proof.
  split.
  - intros [_ [_ t]]. exact (proj1 (typed b n) t).
  - intro eq. exact (conj (DecisionChurch.ballot formed state true)
      (conj leaf_type (proj2 (typed b n) eq))).
Qed.

Theorem contrast b n :
  exists X, read [] 0 (run (hide b n)) = Some X /\
    (VExprWF E 0 [] X <-> b = true) /\
    (forall f, whnf f ds [] empty_context (run (hide b n)) =
      whnf f ds [] empty_context (run (hide (negb b) 0))).
Proof.
  destruct (DecisionTree.readable readable (valid_hide b n)) as [X rx].
  exists X. split;[exact rx|]. split.
  - rewrite (@DecisionTyping.exact tr E formed state 0 [] I [] 0 p q readable
      (choose true) arm (compare b n) X (valid_hide b n) rx).
    exact (hidden b n).
  - intro f. now rewrite !hidden_cost.
Qed.
End Typing.

Print Assumptions valid_compare.
Print Assumptions valid_hide.
Print Assumptions leaf_cost.
Print Assumptions cost.
Print Assumptions hidden_cost.
Print Assumptions leaf_type.
Print Assumptions typed.
Print Assumptions hidden.
Print Assumptions contrast.
