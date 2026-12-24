(** Checking a body and an independently chosen header, possibly
    of a very different size. The two trees need not agree. *)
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

Definition matches t u c b d := Bool.eqb c b && DExecCross.same t u c d.

Lemma agrees t u c b d : matches t u c b d = true <-> c = b /\ (t = u /\ c = d).
Proof. unfold matches. rewrite andb_true_iff,Bool.eqb_true_iff,DExecCross.agreement. reflexivity. Qed.

Definition fee t u k c b d :=
  if Bool.eqb c b then Nat.max (price t k) (DExecTarget.charge t u k c d) else price t k.

Definition checked {A} t u k c b d f (x:A) :=
  if fee t u k c b d <=? f then if matches t u c b d then Accept x else Reject TypeMismatch
  else Decline OutOfFuel.

Definition equality t u k c b d f :=
  _ <- checked t u k c b d f tt ;;
    if S (DExecTarget.charge t u k c d) <=? f then Accept tt else Decline OutOfFuel.

Lemma lower t u k c b d : 9 <= fee t u k c b d /\ 5+spine t <= fee t u k c b d.
Proof. unfold fee,price,infer_cost. destruct (Bool.eqb c b);lia. Qed.



Theorem type_check t u k c j b d f :
  check f ds [] empty_context (gate t k c j b) (statement u d) = checked t u k c b d f tt.
Proof.
  unfold check. rewrite header.
  destruct (Nat.leb_spec 2 f) as [hi|lo].
  - cbn [Syntax.bind]. pose proof (infer_call t k c j b f) as h. unfold synth in h. rewrite h.
    unfold checked,fee,matches.
    destruct (Bool.eqb c b);cbn [andb];destruct (Nat.leb_spec (price t k) f);try reflexivity.
    + cbn [Syntax.bind]. rewrite DExecTarget.different_headers.
      destruct (Nat.leb_spec (DExecTarget.charge t u k c d) f),
        (Nat.leb_spec (Nat.max (price t k) (DExecTarget.charge t u k c d)) f);try lia;
        destruct (DExecCross.same t u c d);reflexivity.
    + destruct (Nat.leb_spec (Nat.max (price t k) (DExecTarget.charge t u k c d)) f);[lia|reflexivity].
  - unfold checked. pose proof (lower t u k c b d).
    destruct (Nat.leb_spec (fee t u k c b d) f);[lia|reflexivity].
Qed.

Theorem checked_equality t u k c j b d f :
  check_defeq f ds [] empty_context (gate t k c j b) (arm u d) = equality t u k c b d f.
Proof.
  unfold check_defeq,equality.
  rewrite <- (type_check t u k c j b d f). unfold check. rewrite header.
  pose proof (infer_call t k c j b f) as h. unfold synth in h. rewrite h.
  destruct f as [|[|n]];try reflexivity.
  change (S (S n)) with (2+n).
  cbn [Syntax.bind].
  pose proof (DExecFrontExpect.arm_infer u d n) as a. unfold synth in a. rewrite a.
  destruct (price t k <=? 2+n), (Bool.eqb c b);try reflexivity.
  cbn [Syntax.bind]. rewrite DExecTarget.different_headers.
  destruct (DExecTarget.charge t u k c d <=? 2+n);[|reflexivity].
  destruct (DExecCross.same t u c d) eqn:e;[|reflexivity].
  cbn [Syntax.bind require]. rewrite DExecRaw.cross,e.
  destruct (S (DExecTarget.charge t u k c d) <=? 2+n);reflexivity.
Qed.

Lemma test t u k c j b d f :
  check_defeq f ds [] empty_context (gate t k c j b) (arm u d) = Accept tt <->
    S (DExecBridge.complete t k) <= f /\ t = u /\ c = b /\ c = d.
Proof.
  destruct (DExecCross.same t u c d) eqn:h.
  - apply DExecCross.agreement in h as [<- <-]. rewrite DExecBridge.checked_pass. tauto.
  - rewrite checked_equality. unfold equality,checked,matches. rewrite h,andb_false_r.
    assert (ne : ~ (t = u /\ c = b /\ c = d)).
    { intros [<- [<- <-]]. rewrite DExecTarget.self,Bool.eqb_reflx in h. discriminate. }
    destruct (fee t u k c b d <=? f);cbn [Syntax.bind];intuition discriminate.
Qed.

Theorem checked_iff tr E t u k c j b d f :
  chunks ds -> certified ds tr E ->
  (check_defeq f ds [] empty_context (gate t k c j b) (arm u d) = Accept tt <->
   S (DExecBridge.complete t k) <= f /\
   VIsDefEqU E 0 [] (DLeafDecl.term t k c j b) (DLeafDecl.answer u d)).
Proof. intros ok cert. rewrite test,(DLeafApart.cross_equal ok cert). reflexivity. Qed.

Print Assumptions agrees.
Print Assumptions lower.
Print Assumptions type_check.
Print Assumptions checked_equality.
Print Assumptions test.
Print Assumptions checked_iff.
