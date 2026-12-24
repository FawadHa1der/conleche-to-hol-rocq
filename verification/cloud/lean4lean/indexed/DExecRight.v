(** A right comb probes a different statistic. Count the initial
    segment of right turns whose left siblings are all leaves.
    Compare this count with an arbitrary threshold in a single trial. *)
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

From Joint Require Import DExecLeft.
From Joint Require ShapeAlphaTwins.

Local Abbreviation R := ShapeAlphaTwins.right_comb.
Local Abbreviation F := DExecCross.fee.

Fixpoint prefix u :=
  match u with fork leaf y => S (prefix y) | _ => 0 end.

Lemma exact n : prefix (R n) = n.
Proof. induction n;[reflexivity|]. cbn [ShapeAlphaTwins.right_comb prefix]. lia. Qed.

Lemma start k c : DExecCell.leaf_cost k c c = base k + 2.
Proof. unfold DExecCell.leaf_cost,DExecCell.test,base. rewrite Bool.eqb_reflx. lia. Qed.

Lemma same n u k c :
  F (R n) u k c c =
    if n =? 0 then
      match u with leaf => base k+2 | _ => 4 end
    else if prefix u =? 0 then 5 else base k + 2 + Nat.min n (prefix u).
Proof.
  revert u. induction n as [|n ih];intros [|[|x y] z].
  - apply start.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change (S (if Bool.eqb c c then Nat.max (DExecCell.leaf_cost k c c) (F (R n) z k c c)
               else DExecCell.leaf_cost k c c) =
            base k+2+Nat.min (S n) (S (prefix z))).
    rewrite Bool.eqb_reflx,start,ih. unfold base.
    destruct (Nat.eqb_spec n 0);[destruct z;lia|].
    destruct (Nat.eqb_spec (prefix z) 0);lia.
  - reflexivity.
Qed.

Lemma price_bound n k : n+2 <= k -> price (R n) k = base k.
Proof.
  pose proof (ShapeAlphaTwins.right n). pose proof (DExecAlphaRange.range (R n)).
  rewrite DExecAlphaRange.formula. unfold infer_cost,spine,base. lia.
Qed.

Lemma timing n u k c : S n + 2 <= k ->
  budget opaque (R (S n)) u k c c c =
   if prefix u =? 0 then base k else base k+3+Nat.min (S n) (prefix u).
Proof.
  intro high. pose proof (ShapeAlphaTwins.right (S n)).
  unfold budget,barrier,fee,DExecTarget.charge.
  rewrite Bool.eqb_reflx,price_bound,same by assumption. unfold base,spine.
  change (S n =? 0) with false.
  destruct (Nat.eqb_spec (prefix u) 0);lia.
Qed.

Definition query n k c j u f :=
  admit f ds (request opaque (R n) u k c j c c).

Theorem threshold n k c j u m : m < n -> n+2 <= k ->
  query n k c j u (base k+3+m) =
    if m <? prefix u then Decline OutOfFuel else Reject TypeMismatch.
Proof.
  destruct n as [|n];[lia|]. intros bound high.
  unfold query. rewrite admission by discriminate. rewrite timing by assumption.
  unfold matches. rewrite Bool.eqb_reflx.
  destruct (Nat.ltb_spec m (prefix u)) as [early|late].
  - rewrite (proj2 (Nat.eqb_neq (prefix u) 0) ltac:(lia)).
    rewrite (proj2 (Nat.leb_gt (base k + 3 + Nat.min (S n) (prefix u)) (base k + 3 + m)) ltac:(lia)).
    reflexivity.
  - assert (ne : DExecCross.same (R (S n)) u c c = false).
    { destruct (DExecCross.same (R (S n)) u c c) eqn:e;[|reflexivity].
      apply DExecCross.agreement in e as [<- _]. rewrite exact in late. lia. }
    rewrite ne.
    destruct (prefix u =? 0);
      match goal with
      | |- (if ?x <=? ?y then _ else _) = _ => rewrite (proj2 (Nat.leb_le x y) ltac:(lia))
      end;reflexivity.
Qed.

Print Assumptions exact.
Print Assumptions start.
Print Assumptions same.
Print Assumptions price_bound.
Print Assumptions timing.
Print Assumptions threshold.
