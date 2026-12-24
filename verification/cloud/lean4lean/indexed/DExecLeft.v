(** A left comb compares the hidden header exactly down its left
    spine. Checking right branches can never increase this cost. *)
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


From Joint Require Import DExecMixAdmit DExecSpectrum DExecAlphaSharp.
From Joint Require DExecCell.

Local Abbreviation F := DExecCross.fee.

Lemma right n : right_depth (comb n) <= 1.
Proof. destruct n;[apply Nat.le_0_l|reflexivity]. Qed.

Lemma head n x y k c d :
  F (comb (S n)) (fork x y) k c d = S (F (comb n) x k c d).
Proof.
  change (comb (S n)) with (fork (comb n) leaf). cbn [DExecCross.fee].
  destruct (DExecCross.same (comb n) x c d) eqn:e;[|reflexivity].
  apply DExecCross.agreement in e as [<- <-].
  rewrite DExecTarget.self_fee,Bool.eqb_reflx.
  rewrite Nat.max_l;[reflexivity|].
  destruct y;cbn [DExecCross.fee];unfold DExecCell.leaf_cost,DExecCell.test;lia.
Qed.

Theorem cost n u k c d :
  F (comb n) u k c d =
    if n =? left_depth u then DExecCell.leaf_cost k c d + n
    else Nat.min (n+4) (6+left_depth u).
Proof.
  revert u. induction n as [|n ih];intros [|x y].
  - cbn [left_depth Nat.eqb]. rewrite Nat.add_0_r. reflexivity.
  - reflexivity.
  - destruct n;[reflexivity|]. change (6 = Nat.min (S (S n)+4) 6). lia.
  - rewrite head,ih. cbn [left_depth Nat.eqb].
    destruct (n =? left_depth x);lia.
Qed.

Definition base k := Nat.max 9 (5+k).

Lemma inference n k :
  price (comb n) k = Nat.max (base k) (n-5).
Proof.
  rewrite DExecAlphaRange.formula,worst. pose proof (right n).
  unfold infer_cost,spine,base. lia.
Qed.

Definition cutoff n u k c d :=
  if n =? left_depth u then base k + n + (if Bool.eqb c d then 3 else 1)
  else Nat.max (Nat.max (base k) (n-5)) (Nat.min (n+5) (7+left_depth u)).

Theorem threshold n u k c d :
  budget opaque (comb n) u k c c d = cutoff n u k c d.
Proof.
  unfold budget,fee,barrier,DExecTarget.charge. rewrite Bool.eqb_reflx,inference,cost.
  pose proof (right n). unfold cutoff,spine,DExecCell.leaf_cost,DExecCell.test,base.
  destruct (n =? left_depth u), (Bool.eqb c d);lia.
Qed.

Print Assumptions right.
Print Assumptions head.
Print Assumptions cost.
Print Assumptions inference.
Print Assumptions threshold.
