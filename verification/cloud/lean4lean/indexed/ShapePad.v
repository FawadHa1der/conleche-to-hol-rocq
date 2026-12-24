(** Vary the common suffix while keeping exactly the trial language
    and strategy type of ShapeAudit. *)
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

Definition hide p w := code (w ++ repeat false p).
Definition reply_at p w s u d f :=
  admit f ds (request s (hide p w) u 0 true 0 true d).

Fixpoint execute p m (t:strategy m) w :=
  match t with
  | finish x => x
  | ask s u d f kont => execute p (kont (reply_at p w s u d f)) w
  end.

Definition solves_at p n m (t:strategy m) :=
  forall w, length w = n -> execute p t w = w.

Lemma old m (t:strategy m) w : execute 30 t w = run t w.
Proof. induction t;cbn [execute run];auto. Qed.

Lemma reveals p w v f : 12 + length w + p <= f ->
  ((exists out, reply_at p w opaque (hide p v) true f = Accept out) <-> w = v).
Proof.
  intro hi. unfold reply_at,hide. split.
  - intros [out yes]. apply ShapeMixAdmit.acceptance in yes;[|discriminate].
    destruct yes as [_ [-> good]].
    apply (validate opaque _ _ _ _ _ _ _ ltac:(discriminate)) in good as [same _].
    apply ShapeHistoryWords.unique in same. now apply app_inv_tail in same.
  - intros <-. eexists. apply ShapeMixAdmit.one_header.
    rewrite length_app, repeat_length. split;[lia|reflexivity].
Qed.

Print Assumptions old.
Print Assumptions reveals.
