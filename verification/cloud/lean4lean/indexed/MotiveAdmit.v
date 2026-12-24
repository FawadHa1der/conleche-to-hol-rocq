(** A public test for realizing the actual scanned history.
    Includes definitions with any hints, theorems and safe opaques. *)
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

Definition input s k c j b d :=
  submit s BodyChecks.fresh [] (statement d) (gate k c j b).

Lemma submit_value s k c j b d n : s <> assumption ->
  admit (2+n) ds (input s k c j b d) =
    (_ <- check (2+n) ds [] empty_context (gate k c j b) (statement d) ;;
     Accept (candidate s k c j b d)).
Proof.
  intro has. pose proof (GateAdmit.scope_of_read (MotiveDecl.term_read k c j b)) as ok.
  destruct s;[contradiction| | | ]; unfold input,submit,admit,checked_constant; rewrite ok;
    destruct d;reflexivity.
Qed.

Theorem admission s k c j b d f : s <> assumption ->
  admit f ds (input s k c j b d) =
    checked f k c b d (candidate s k c j b d).
Proof.
  intro has. destruct f as [|[|n]].
  - destruct s;[contradiction| | | ];destruct d;reflexivity.
  - destruct s;[contradiction| | | ];destruct d;reflexivity.
  - change (S (S n)) with (2+n).
    rewrite (submit_value k c j b d n has),type_check. unfold checked.
    destruct (cost k <=? 2+n),(matches c b d);reflexivity.
Qed.

Theorem admission_iff s k c j b d f out : s <> assumption ->
  (admit f ds (input s k c j b d) = Accept out <->
    cost k <= f /\ out = candidate s k c j b d /\ realizable out).
Proof.
  intro has. rewrite (admission k c j b d f has). unfold checked.
  split.
  - destruct (Nat.leb_spec (cost k) f);[|discriminate].
    destruct (matches c b d) eqn:m;[|discriminate].
    intro h. injection h as <-. rewrite (good_history s k c j b d has),<-agrees. auto.
  - intros [enough [-> hist]]. rewrite (proj2 (Nat.leb_le _ _) enough).
    rewrite (good_history s k c j b d has),<-agrees in hist. now rewrite hist.
Qed.

Corollary certificate_iff s k c j b d f : s <> assumption ->
  ((exists out, admit f ds (input s k c j b d) = Accept out) <->
    cost k <= f /\ certifiable (candidate s k c j b d)).
Proof.
  intro has. rewrite (good_certificate s k c j b d has),<-(good_history s k c j b d has).
  split.
  - intros [out h]. apply admission_iff in h;[|exact has]. destruct h as [le [-> ok]]. auto.
  - intros [le ok]. exists (candidate s k c j b d). apply admission_iff;auto.
Qed.

Print Assumptions submit_value.
Print Assumptions admission.
Print Assumptions admission_iff.
Print Assumptions certificate_iff.
