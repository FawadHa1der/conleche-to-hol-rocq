(** For two hidden bits and at most 27 padding slots an adaptive
    procedure can use a timeout as the answer to its first question. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.

From Joint Require Import ShapePad.

Lemma high p b :
  11 <= ShapeCross.fee (hide p [true;b]) (hide p [true;true]) 0 true true.
Proof.
  unfold hide,code. cbn [app turns ShapeCross.fee ShapeCross.same Bool.eqb andb].
  destruct (ShapeCross.same _ _ _ _);lia.
Qed.

Lemma low p b :
  ShapeCross.fee (hide p [false;b]) (hide p [true;true]) 0 true true = 9.
Proof. destruct b,p;reflexivity. Qed.

Theorem signal p a b : p <= 27 ->
  reply_at p [a;b] opaque (hide p [true;true]) true 11 =
    if a then Decline OutOfFuel else Reject TypeMismatch.
Proof.
  intro lim. unfold reply_at. rewrite ShapeMixAdmit.admission by discriminate.
  unfold budget,ShapeMixed.fee,ShapeTarget.charge. cbn [Bool.eqb barrier].
  destruct a.
  - pose proof (high p b) as bound.
    match goal with
    | |- context[?x <=? 11] => rewrite (proj2 (Nat.leb_gt x 11) ltac:(lia))
    end. reflexivity.
  - rewrite low. unfold hide. rewrite ShapeHistoryWords.inference_fee.
    rewrite length_app,repeat_length. cbn [length].
    assert (neq : ShapeMixed.matches (hide p [false;b]) (hide p [true;true]) true true true = false).
    { destruct b;reflexivity. }
    unfold hide in neq. rewrite neq.
    rewrite (proj2 (proj2 (proj2 (parameters ([false;b] ++ repeat false p))))).
    match goal with
    | |- context[?x <=? 11] => rewrite (proj2 (Nat.leb_le x 11) ltac:(lia))
    end. reflexivity.
Qed.

Definition flag (ans:result environment) :=
  match ans with Decline OutOfFuel => true | _ => false end.

Definition accepted (ans:result environment) :=
  match ans with Accept _ => true | _ => false end.

Definition second p a : strategy 1 :=
  ask opaque (hide p [a;true]) true (14+p) (fun ans => finish [a;accepted ans]).

Definition two p : strategy 2 :=
  ask opaque (hide p [true;true]) true 11 (fun ans => second p (flag ans)).

Lemma last_bit p a b :
  accepted (reply_at p [a;b] opaque (hide p [a;true]) true (14+p)) = b.
Proof.
  pose proof (@reveals p [a;b] [a;true] (14+p) (le_n _)) as dec.
  destruct (reply_at p [a;b] opaque (hide p [a;true]) true (14+p)) eqn:r.
  { assert (eq : [a;b] = [a;true]) by (apply dec;eauto). now injection eq as ->. }
  all: destruct b;[|reflexivity];destruct (proj2 dec eq_refl) as [out bad];discriminate.
Qed.

Theorem solves_two p : p <= 27 -> solves_at p 2 (two p).
Proof.
  intros lim [|a [|b [|x xs]]] len;try discriminate.
  unfold two. cbn [execute]. rewrite (signal a b lim).
  replace (flag (if a then Decline OutOfFuel else Reject TypeMismatch)) with a
    by (destruct a;reflexivity).
  unfold second. cbn [execute]. now rewrite last_bit.
Qed.

Print Assumptions high.
Print Assumptions low.
Print Assumptions signal.
Print Assumptions last_bit.
Print Assumptions solves_two.
