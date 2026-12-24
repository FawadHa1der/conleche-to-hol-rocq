(** Recover the number of leading left-leaf forks using only actual
    opaque admission replies on right combs. The lower bound allows
    a continuation to see the entire returned environment. *)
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

From Joint Require Import DExecLeft DExecRight.
From Joint Require ShapeAlphaTwins.

Local Abbreviation R := ShapeAlphaTwins.right_comb.

Record question := ask {
  height:nat; delay:nat; tag:bool; wait:nat; fuel:nat
}.

Definition run q t := query (height q) (delay q) (tag q) (wait q) t (fuel q).
Definition cut m := ask (S m) (S m+2) true 0 (base (S m+2)+3+m).

Lemma above m t :
  run (cut m) t = if m <? prefix t then Decline OutOfFuel else Reject TypeMismatch.
Proof. exact (@DExecRight.threshold (S m) (S m+2) true 0 t m (le_n _) (le_n _)). Qed.

Fixpoint pack p :=
  match p with
  | 0 => fork (fork leaf leaf) leaf
  | S n => fork leaf (pack n)
  end.

Lemma dimensions p : prefix (pack p) = p /\ right_depth (pack p) = S p.
Proof. induction p;cbn [pack prefix right_depth];lia. Qed.

Lemma away n p c : DExecCross.same (R n) (pack p) c c = false.
Proof.
  destruct (DExecCross.same _ _ _ _) eqn:yes;[|reflexivity].
  apply DExecCross.agreement in yes as [eq _].
  pose proof (dimensions p). rewrite <- eq,DExecRight.exact in H.
  pose proof (ShapeAlphaTwins.right n). lia.
Qed.

Definition limit q p :=
  budget opaque (R (height q)) (pack p) (delay q) (tag q) (tag q) (tag q).

Lemma binary q p : run q (pack p) =
  if limit q p <=? fuel q then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  unfold run,query,limit. rewrite admission by discriminate.
  unfold matches. rewrite away,andb_false_r. reflexivity.
Qed.

Lemma growing q p r : p <= r -> limit q p <= limit q r.
Proof.
  intro le. unfold limit,budget,barrier,fee,DExecTarget.charge.
  rewrite Bool.eqb_reflx,!DExecRight.same,!(proj1 (dimensions _)).
  destruct (height q =? 0).
  - destruct p,r;cbn [pack];lia.
  - unfold base. destruct (Nat.eqb_spec p 0),(Nat.eqb_spec r 0);lia.
Qed.

Inductive strategy : nat -> Type :=
| stop (answer:nat) : strategy 0
| step {m} (q:question) (cont:result environment -> strategy m) : strategy (S m).

Fixpoint execute m (s:strategy m) t :=
  match s with
  | stop answer => answer
  | step q cont => execute (cont (run q t)) t
  end.

Definition solves k m (s:strategy m) :=
  forall t, prefix t < k -> execute s t = prefix t.

Fixpoint bisect m lo : strategy m :=
  match m with
  | 0 => stop lo
  | S n =>
    let mid := lo+2^n in
    step (cut (mid-1)) (fun r =>
      match r with Decline OutOfFuel => bisect n mid | _ => bisect n lo end)
  end.

Lemma search m lo t : lo <= prefix t < lo+2^m -> execute (bisect m lo) t = prefix t.
Proof.
  revert lo. induction m as [|m ih];intros lo range;[cbn in *;lia|].
  assert (pos : 2^m <> 0) by (apply Nat.pow_nonzero;lia).
  rewrite Nat.pow_succ_r in range by lia.
  cbn [bisect execute]. rewrite above.
  destruct (Nat.ltb_spec (lo+2^m-1) (prefix t));apply ih;lia.
Qed.

Fixpoint outcomes m (s:strategy m) : list nat :=
  match s with
  | stop x => [x]
  | step q cont =>
    outcomes (cont (Decline OutOfFuel)) ++ outcomes (cont (Reject TypeMismatch))
  end.

Lemma extent m (s:strategy m) : length (outcomes s) = 2^m.
Proof.
  induction s as [x|m q cont ih];[reflexivity|].
  cbn [outcomes]. rewrite length_app,!ih,Nat.pow_succ_r by lia. lia.
Qed.

Lemma contains m (s:strategy m) p :
  In (execute s (pack p)) (outcomes s).
Proof.
  induction s as [x|m q cont ih];[cbn;auto|].
  cbn [execute outcomes]. rewrite binary. apply in_app_iff.
  destruct (limit q p <=? fuel q);auto.
Qed.

Theorem optimum k m : (exists s:strategy m, solves k s) <-> k <= 2^m.
Proof.
  split.
  - intros [s ok]. rewrite <- (extent s),<- (length_seq k 0).
    apply NoDup_incl_length;[apply seq_NoDup|].
    intros p member. apply in_seq in member. pose proof (contains s p) as h.
    rewrite ok,(proj1 (dimensions _)) in h;[assumption|rewrite (proj1 (dimensions _));lia].
  - intro ok. exists (bisect m 0). intros t bound. apply search;lia.
Qed.

Print Assumptions above.
Print Assumptions dimensions.
Print Assumptions away.
Print Assumptions binary.
Print Assumptions growing.
Print Assumptions search.
Print Assumptions extent.
Print Assumptions contains.
Print Assumptions optimum.
