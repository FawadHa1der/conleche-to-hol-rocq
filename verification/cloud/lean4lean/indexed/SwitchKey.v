(** In the seven-action history, the major of the dual eliminator
    is computed by Direct. Direct first forces a transparent alias.
    Every choice therefore exercises both eliminators and delta. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.
From LeanPort Require Import EagerPolicy WhnfPolicy.
From Joint Require Import ArrowMachine RunHeadMachine NestedPlan NestedLoop
  NestedActive NestedReflect MixedLoop MixedLookup MixedActive MixedReflect
  JointRest JointSafety JointRoute JointStop JointIdle.
From Joint Require Reopen.
From Joint Require Import MixedPublic JointLoop JointCore.
From Joint Require Import JointPublic BodyChecks IotaRun IotaRunTyped.
From Joint Require MixedExample.

Definition lam := ELam NameAnon BDefault.
Definition branch_index (b:bool) := selector one (side b 1 0).
Definition tag_type b := EApp (EConst nameB [one]) (branch_index b).
Definition motive b := lam prop (lam (EApp Singleton.B (EBVar 0)) (tag_type b)).
Definition key b := redex LZero (motive b) (lam prop (TwinStep.ctor b one))
  (p one) (value one).
Definition select := lam (eT one)
  (lam (EApp (EConst nameB [one]) (EBVar 0)) truth).
Definition gate b l r := TwinStep.call one select l r (branch_index b) (key b).

Lemma single : entries ds Direct.
Proof. split;reflexivity. Qed.
Lemma twin : both ds.
Proof. constructor;reflexivity. Qed.

Section Cost.
Variables (ps:list name) (g:Syntax.context).

Lemma held : plan ds ps g (value one) (make one) (resume 0 (last 1)).
Proof.
  apply (@NestedPlan.delta ds ps g (value one) 0 (make one) (make one) (last 1)).
  - intro k. reflexivity.
  - reflexivity.
  - reflexivity.
  - apply stop;try reflexivity. intros [|k];reflexivity.
Qed.

Lemma unlock b : plan ds ps g (key b) (TwinStep.ctor b one)
  (fork (resume 0 (last 1)) (NestedPlan.beta (last 0))).
Proof.
  unfold key. apply (@node ds ps g LZero (motive b) (lam prop (TwinStep.ctor b one))
    (p one) (value one) (p one) [] _ _ _).
  - reflexivity.
  - exact held.
  - apply le_n_S,le_n_S,Nat.le_0_l.
  - apply (@NestedPlan.batch ds ps g NameAnon BDefault prop (TwinStep.ctor b one) (p one) []).
    destruct b;apply stop;try reflexivity;intro k;reflexivity.
Qed.

Theorem open_key b k :
  whnf_method (checker (S k) ds ps) g (key b) = timed 3 k (TwinStep.ctor b one).
Proof.
  pose proof (exact_cost (ds:=ds) eq_refl single (unlock b) limit k) as h. exact h.
Qed.

Theorem choose_core b l r k :
  core (S (S k)) ds ps g (gate b l r) =
    if 3 <=? k then core k ds ps g (side b l r) else Decline OutOfFuel.
Proof.
  etransitivity;[exact (@TwinCore.run ds ps g twin one eq_refl select l r
    (branch_index b) (key b) [] k)|].
  unfold core_to_constructor. rewrite open_key. unfold timed.
  destruct (3 <=? k);[|reflexivity].
  destruct b;[exact (@arm ds ps g one select l r (p one) (value one) [] k true)|
    exact (@arm ds ps g one select l r (p one) (value one) [] k false)].
Qed.
End Cost.

Print Assumptions single.
Print Assumptions twin.
Print Assumptions held.
Print Assumptions unlock.
Print Assumptions open_key.
Print Assumptions choose_core.
