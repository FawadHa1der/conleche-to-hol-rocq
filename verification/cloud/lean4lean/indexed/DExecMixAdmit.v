(** Admission against an independently chosen tree. A long right
    spine in the proposed header alone can delay theorem rejection. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require DLeafSub DExecLevel ShapeCompare DExecFrontSort DExecFrontExpect DLeafDecl.
From Joint Require DExecTarget DExecPre.
From Joint Require Import DExecAlphaBase DExecInfer.
From Joint Require DExecRaw DExecSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory DLeafHistory DExecSubmit DExecPublic.
From Joint Require DLeafExact DExecRun DExecAlphaRange.
From Joint Require DExecCross DLeafApart DExecBridge DLeafHistoryApart GateAdmit.
From Joint Require Import DExecMixed DLeafHistoryApart.


Definition request s t u k c j b d :=
  submit s BodyChecks.fresh [] (statement u d) (gate t k c j b).

Theorem submit_value s t u k c j b d f : s <> assumption ->
  admit f ds (request s t u k c j b d) =
  if barrier s u <=? f then
    (_ <- check f ds [] empty_context (gate t k c j b) (statement u d) ;;
      Accept (put s u d t k c j b))
  else Decline OutOfFuel.
Proof.
  intro has. pose proof (GateAdmit.scope_of_read (DLeafDecl.term_read t k c j b)) as ok.
  destruct s;[contradiction| | | ]; unfold request,submit,admit,checked_constant,barrier;
    rewrite !header_check,ok.
  all: try rewrite proposition_check.
  all: destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (spine u))) f);try lia;reflexivity.
Qed.

Definition budget s t u k c b d :=
  Nat.max (barrier s u) (fee t u k c b d).

Theorem admission s t u k c j b d f : s <> assumption ->
  admit f ds (request s t u k c j b d) =
  if budget s t u k c b d <=? f then
    if matches t u c b d then Accept (put s u d t k c j b)
    else Reject TypeMismatch
  else Decline OutOfFuel.
Proof.
  intro h. rewrite (submit_value t u k c j b d f h), DExecMixed.type_check.
  unfold budget, checked.
  destruct (Nat.leb_spec (barrier s u) f), (Nat.leb_spec (fee t u k c b d) f),
    (Nat.leb_spec (Nat.max (barrier s u) (fee t u k c b d)) f);try lia;
    destruct (matches t u c b d);reflexivity.
Qed.

Theorem acceptance s t u k c j b d f out : s <> assumption ->
  (admit f ds (request s t u k c j b d) = Accept out <->
    DExecBridge.complete t k <= f /\ out = put s u d t k c j b /\ realizable out).
Proof.
  intro h. destruct (DExecCross.same t u c d) eqn:e.
  - apply DExecCross.agreement in e as [<- <-]. exact (DExecBridge.admission_iff t k c j b c f out h).
  - rewrite (admission t u k c j b d f h). unfold matches. rewrite e,andb_false_r.
    split;[destruct (budget s t u k c b d <=? f);discriminate|].
    intros [_ [-> valid]]. apply (validate s u d t k c j b h) in valid as [<- [<- <-]].
    rewrite DExecTarget.self,Bool.eqb_reflx in e. discriminate.
Qed.

Theorem accepted s tr E t u k c j b d f :
  s <> assumption -> chunks ds -> certified ds tr E ->
  ((exists out, admit f ds (request s t u k c j b d) = Accept out) <->
    DExecBridge.complete t k <= f /\ VHasType E 0 [] (DLeafDecl.term t k c j b) (DLeafDecl.header u d)).
Proof.
  intros h ok cert. rewrite (DLeafApart.cross_type ok cert),<-(validate s u d t k c j b h).
  setoid_rewrite (acceptance t u k c j b d f _ h).
  split;[intros [out [le [-> valid]]];auto|intros [le valid];exists (put s u d t k c j b);auto].
Qed.

Print Assumptions submit_value.
Print Assumptions admission.
Print Assumptions acceptance.
Print Assumptions accepted.
