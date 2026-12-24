(** Acceptance is equivalent to the corresponding declarative judgement
    plus the exact fuel inequality. Raw comparison needs a typing premise. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect Motive.
From Joint Require Import MotiveInfer.
From Joint Require MotiveUnder.
From Joint Require MotiveCompare MotiveRaw MotiveRun MotiveDecl MotiveDeclExact.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory MotiveDeclOpaque MotivePublic.
From Joint Require GateAdmit.

From Joint Require Import MotiveAdmit.

Theorem disagreement k j b f :
  3+j <= f -> S (cost k) <= f ->
  let x := gate k (negb b) j b in
  whnf f ds [] empty_context x = Accept (arm b) /\
  defeq f ds [] empty_context x (arm b) = Accept false /\
  defeq f ds [] empty_context x (arm (negb b)) = Accept true /\
  (forall d, check_defeq f ds [] empty_context x (arm d) = Reject TypeMismatch) /\
  (forall s d, s <> assumption ->
    admit f ds (input s k (negb b) j b d) = Reject TypeMismatch).
Proof.
  intros ev cmp x. unfold x. rewrite MotiveRun.public,!MotiveRaw.raw.
  unfold timed. rewrite (proj2 (Nat.leb_le _ _) ev), (proj2 (Nat.leb_le _ _) cmp).
  assert (yes : (cost k <=? f) = true) by (apply Nat.leb_le;lia).
  repeat split;try (destruct b;reflexivity).
  - intro d. rewrite checked_equality. unfold equality,checked,matches.
    rewrite yes. destruct b;reflexivity.
  - intros s d has. rewrite (admission k (negb b) j b d f has).
    unfold checked,matches. rewrite yes. destruct b;reflexivity.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Theorem inference k c j b f :
  (exists y, infer f ds [] empty_context (gate k c j b) = Accept y) <->
    cost k <= f /\ VExprWF E 0 [] (MotiveDecl.term k c j b).
Proof.
  rewrite (MotiveDeclExact.exact_wf formed state).
  pose proof (MotiveInfer.infer_call k c j b f) as i. unfold synth in i.
  setoid_rewrite i. unfold verdict. rewrite <-Bool.eqb_true_iff.
  destruct (Nat.leb_spec (cost k) f), (Bool.eqb c b);split;
    try (intros [y h];discriminate);try (intros [h _];lia);eauto.
Qed.

Theorem equality_iff k c j b d f :
  check_defeq f ds [] empty_context (gate k c j b) (arm d) = Accept tt <->
    S (cost k) <= f /\ VIsDefEqU E 0 [] (MotiveDecl.term k c j b) (MotiveDecl.answer d).
Proof.
  rewrite (MotiveDeclExact.exact_equal formed state),<-agrees,checked_equality.
  unfold equality,checked. destruct (Nat.leb_spec (cost k) f),
    (matches c b d), (Nat.leb_spec (S (cost k)) f);cbn [Syntax.bind];intuition discriminate || lia.
Qed.

Theorem raw_typed k c j b d f : VExprWF E 0 [] (MotiveDecl.term k c j b) ->
  (defeq f ds [] empty_context (gate k c j b) (arm d) = Accept true <->
   check_defeq f ds [] empty_context (gate k c j b) (arm d) = Accept tt).
Proof.
  rewrite (MotiveDeclExact.exact_wf formed state), equality_iff,
    (MotiveDeclExact.exact_equal formed state),MotiveRaw.raw.
  intros ->. destruct (Nat.leb_spec (S (cost k)) f), b,d; cbn [Bool.eqb];intuition discriminate || lia.
Qed.

Theorem accepted s k c j b d f : s <> assumption ->
  ((exists out, admit f ds (input s k c j b d) = Accept out) <->
   cost k <= f /\ VHasType E 0 [] (MotiveDecl.term k c j b) (MotiveDecl.header d)).
Proof.
  intro has. rewrite (MotiveAdmit.certificate_iff k c j b d f has),
    (good_certificate s k c j b d has), (MotiveDeclExact.exact_type formed state). reflexivity.
Qed.

End History.

Print Assumptions disagreement.
Print Assumptions inference.
Print Assumptions equality_iff.
Print Assumptions raw_typed.
Print Assumptions accepted.
