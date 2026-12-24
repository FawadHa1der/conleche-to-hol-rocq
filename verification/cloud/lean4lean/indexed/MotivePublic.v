(** The reference fibre matters even when the major agrees with the index.
    Checked equality needs one extra unit only after the types agree. *)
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

Definition matches c b d := Bool.eqb c b && Bool.eqb c d.

Lemma agrees c b d : matches c b d = true <-> c = b /\ c = d.
Proof. unfold matches. rewrite andb_true_iff, !Bool.eqb_true_iff. reflexivity. Qed.

Definition checked {A} f k c b d (x:A) :=
  if cost k <=? f then if matches c b d then Accept x else Reject TypeMismatch
  else Decline OutOfFuel.

Lemma sorted d n : exists u, sort_of (checker (2+n) ds []) empty_context (statement d) = Accept u.
Proof. destruct d;eexists;reflexivity. Qed.

Lemma minor d n : synth (2+n) (arm d) = Accept (statement d).
Proof. destruct d;reflexivity. Qed.

Theorem type_check k c j b d f :
  check f ds [] empty_context (gate k c j b) (statement d) =
    checked f k c b d tt.
Proof.
  destruct f as [|[|n]];try reflexivity.
  change (S (S n)) with (2+n). destruct (sorted d n) as [u h].
  unfold check. rewrite h. pose proof (MotiveInfer.infer_call k c j b (2+n)) as i.
  unfold synth in i. rewrite i. unfold checked,verdict,matches.
  destruct (cost k <=? 2+n) eqn:e;[|reflexivity].
  destruct (Bool.eqb c b);[|reflexivity].
  cbn [Syntax.bind]. rewrite MotiveCompare.public, e.
  destruct (Bool.eqb c d);reflexivity.
Qed.

Definition equality f k c b d :=
  _ <- checked f k c b d tt ;;
    if S (cost k) <=? f then Accept tt else Decline OutOfFuel.

Theorem checked_equality k c j b d f :
  check_defeq f ds [] empty_context (gate k c j b) (arm d) =
    equality f k c b d.
Proof.
  destruct f as [|[|n]];try reflexivity.
  change (S (S n)) with (2+n).
  pose proof (MotiveInfer.infer_call k c j b (2+n)) as i.
  pose proof (minor d n) as r. unfold synth in i,r.
  unfold check_defeq. rewrite i,r. unfold equality,checked,verdict,matches.
  destruct (cost k <=? 2+n) eqn:e;[|reflexivity].
  destruct (Bool.eqb c b);[|reflexivity].
  cbn [Syntax.bind]. rewrite MotiveCompare.public,e,MotiveRaw.raw.
  destruct (Bool.eqb c d), (S (cost k) <=? 2+n);reflexivity.
Qed.

Print Assumptions agrees.
Print Assumptions sorted.
Print Assumptions minor.
Print Assumptions type_check.
Print Assumptions checked_equality.
