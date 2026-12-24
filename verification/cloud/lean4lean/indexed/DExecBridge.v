(** Successful checks have a simpler fuel law than failures:
    on agreement the depth of the whole tree dominates all shortcuts. *)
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
From Joint Require Import DExecRaw DExecSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory DLeafHistory DExecSubmit DExecPublic.
From Joint Require DLeafExact DExecRun DExecAlphaRange.

Definition complete t k := Nat.max 9 (5+k) + (3+depth t).

Lemma prices t k c :
  price t k <= complete t k /\ fee t k c c c = complete t k /\
  raw_cost t k c c = S (complete t k).
Proof.
  pose proof (DExecAlphaRange.paths t).
  pose proof (DExecAlphaRange.range t).
  unfold fee,raw_cost,DExecTarget.cost,DExecTarget.cmp_cost,complete.
  rewrite Bool.eqb_reflx,DExecAlphaRange.formula. unfold infer_cost,spine. lia.
Qed.

Theorem admission s t k c j b d f : s <> assumption ->
  admit f ds (input s t k c j b d) = checked t k c b d f (candidate s t k c j b d).
Proof.
  intro has. rewrite (submit_value t k c j b d f has),type_check.
  assert (bound : barrier s t <= fee t k c b d)
    by (pose proof (lower t k c b d);destruct s;unfold barrier;lia).
  unfold checked. destruct (Nat.leb_spec (barrier s t) f),
    (Nat.leb_spec (fee t k c b d) f);try lia;destruct (matches c b d);reflexivity.
Qed.

Lemma pass {A} t k c b d f (x y:A) :
  checked t k c b d f x = Accept y <-> complete t k <= f /\ y = x /\ (c=b /\ c=d).
Proof.
  unfold checked. destruct (matches c b d) eqn:test.
  - apply agrees in test as [<- <-]. rewrite (proj1 (proj2 (prices t k c))).
    destruct (Nat.leb_spec (complete t k) f);split;try discriminate;
      try (intro h;injection h as <-;auto);intros [le [-> _]];[reflexivity|lia].
  - rewrite <-agrees,test. destruct (fee t k c b d <=? f);intuition discriminate.
Qed.

Theorem admission_iff s t k c j b d f out : s <> assumption ->
  (admit f ds (input s t k c j b d) = Accept out <->
    complete t k <= f /\ out = candidate s t k c j b d /\ realizable out).
Proof.
  intro h. rewrite (admission t k c j b d f h),pass.
  split;intros [le [-> test]];rewrite (good_history s t k c j b d h) in *;auto.
Qed.

Theorem certificate_iff s t k c j b d f : s <> assumption ->
  ((exists out, admit f ds (input s t k c j b d) = Accept out) <->
    complete t k <= f /\ certifiable (candidate s t k c j b d)).
Proof.
  intro h. rewrite (good_certificate s t k c j b d h).
  setoid_rewrite (admission t k c j b d f h). setoid_rewrite pass.
  split;[intros [out [hi [_ h0]]];auto|intros [hi h0];exists (candidate s t k c j b d);auto].
Qed.

Theorem checked_pass t k c j b d f :
  check_defeq f ds [] empty_context (gate t k c j b) (arm t d) = Accept tt <->
  S (complete t k) <= f /\ c=b /\ c=d.
Proof.
  rewrite checked_equality. unfold equality,checked.
  destruct (matches c b d) eqn:test.
  - apply agrees in test as [<- <-]. destruct (prices t k c) as [_ [a h]].
    rewrite a,h. destruct (Nat.leb_spec (complete t k) f),
      (Nat.leb_spec (S (complete t k)) f);cbn [Syntax.bind];intuition discriminate || lia.
  - rewrite <-agrees,test. destruct (fee t k c b d <=? f);cbn [Syntax.bind];intuition discriminate.
Qed.

Theorem disagreement t k j b f :
  3+j <= f -> S (complete t k) <= f ->
  let x := gate t k (negb b) j b in
  whnf f ds [] empty_context x = Accept (arm t b) /\
  defeq f ds [] empty_context x (arm t b) = Accept false /\
  defeq f ds [] empty_context x (arm t (negb b)) = Accept true /\
  (forall d, check_defeq f ds [] empty_context x (arm t d) = Reject TypeMismatch) /\
  (forall s d, s <> assumption ->
    admit f ds (input s t k (negb b) j b d) = Reject TypeMismatch).
Proof.
  intros ev cmp x. unfold x. rewrite DExecRun.public,!DExecRaw.raw.
  assert (l : left_depth t <= depth t).
  { clear x ev cmp. induction t;cbn [left_depth depth];lia. }
  pose proof (DExecAlphaRange.paths t).
  pose proof (proj1 (prices t k b)) as p.
  assert (yes : (price t k <=? f) = true) by (apply Nat.leb_le;lia).
  assert (all : forall d, (raw_cost t k (negb b) d <=? f) = true).
  { intro d. apply Nat.leb_le. unfold raw_cost,DExecTarget.cost,DExecTarget.cmp_cost,spine. unfold complete in cmp.
    destruct (Bool.eqb (negb b) d);lia. }
  unfold timed. rewrite (proj2 (Nat.leb_le _ _) ev), !all.
  repeat split;try (destruct b;reflexivity).
  - intro d. rewrite checked_equality. unfold equality,checked,fee,matches.
    destruct b;cbn [negb Bool.eqb];rewrite yes;reflexivity.
  - intros s d has. rewrite (admission t k (negb b) j b d f has). unfold checked,fee,matches.
    destruct b;cbn [negb Bool.eqb];rewrite yes;reflexivity.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Theorem inference t k c j b f :
  (exists y, infer f ds [] empty_context (gate t k c j b) = Accept y) <->
    price t k <= f /\ VExprWF E 0 [] (DLeafDecl.term t k c j b).
Proof.
  rewrite (DLeafExact.exact_wf formed state).
  pose proof (infer_call t k c j b f) as i. unfold synth in i.
  setoid_rewrite i. rewrite <-Bool.eqb_true_iff.
  destruct (Nat.leb_spec (price t k) f), (Bool.eqb c b);split;
    try (intros [y h];discriminate);try (intros [h _];lia);eauto.
Qed.

Theorem equality_iff t k c j b d f :
  check_defeq f ds [] empty_context (gate t k c j b) (arm t d) = Accept tt <->
    S (complete t k) <= f /\ VIsDefEqU E 0 [] (DLeafDecl.term t k c j b) (DLeafDecl.answer t d).
Proof. rewrite (DLeafExact.exact_equal formed state). apply checked_pass. Qed.

Theorem raw_typed t k c j b d f : VExprWF E 0 [] (DLeafDecl.term t k c j b) ->
  (defeq f ds [] empty_context (gate t k c j b) (arm t d) = Accept true <->
   check_defeq f ds [] empty_context (gate t k c j b) (arm t d) = Accept tt).
Proof.
  rewrite (DLeafExact.exact_wf formed state),checked_pass,DExecRaw.raw.
  intros ->. destruct (Bool.bool_dec b d) as [<-|ne].
  - rewrite Bool.eqb_reflx,(proj2 (proj2 (prices t k b))).
    destruct (Nat.leb_spec (S (complete t k)) f);intuition discriminate || lia.
  - rewrite (proj2 (Bool.eqb_false_iff b d) ne). destruct (raw_cost t k b d <=? f);intuition discriminate.
Qed.

Theorem accepted s t k c j b d f : s <> assumption ->
  ((exists out, admit f ds (input s t k c j b d) = Accept out) <->
   complete t k <= f /\ VHasType E 0 [] (DLeafDecl.term t k c j b) (DLeafDecl.header t d)).
Proof.
  intro has. rewrite (certificate_iff t k c j b d f has),
    (good_certificate s t k c j b d has),(DLeafExact.exact_type formed state). reflexivity.
Qed.
End History.

Print Assumptions prices.
Print Assumptions admission.
Print Assumptions pass.
Print Assumptions admission_iff.
Print Assumptions certificate_iff.
Print Assumptions checked_pass.
Print Assumptions disagreement.
Print Assumptions inference.
Print Assumptions equality_iff.
Print Assumptions raw_typed.
Print Assumptions accepted.
