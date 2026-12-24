(** A zero shields arbitrary trailing bits from a wrong-turn timeout.
    This lets the adversary keep a whole suffix family in reserve. *)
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
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.
From Joint Require Import GroupTrace.
From Joint Require GroupLower GroupUpper GroupProbe PairMask PairTrace PairUpper.
From Joint Require Import GroupBinary.
From Joint Require Import GroupUniform.
From Joint Require Import GroupPartition.
From Joint Require GroupOptimum GroupBatch.
From Joint Require GroupSixUpper.
From Joint Require GroupSkew.

Definition protect (w xs:list bool) := w++false::xs.

Lemma depth p w xs :
  right_depth (inside p (protect w xs)) <= S (length w).
Proof.
  induction w as [|[|] w ih];[reflexivity| |].
  - change (S (right_depth (inside p (protect w xs))) <= S (S (length w))). lia.
  - change (1<=S (S (length w))). lia.
Qed.

Lemma walk p w xs u t k : 3+length w <= t -> (0<k -> k+8 <= t) ->
  t < cmp p (protect w xs) u true -> label k (recover (length w) u)=label k w.
Proof.
  revert u t k. induction w as [|b w ih];[reflexivity|].
  intros u t k lim lead high. cbn [length] in lim.
  destruct u as [|[|a v] y].
  - rewrite GroupProbe.left in high. pose proof (depth p (b::w) xs). cbn [length] in *. lia.
  - destruct b.
    + change (t < cmp p (true::protect w xs) (fork leaf y) true) in high.
      rewrite GroupSkew.high_turn in high. destruct k as [|k];[reflexivity|].
      specialize (lead ltac:(lia)).
      change (true::label k (recover (length w) y)=true::label k w).
      f_equal. apply (ih y (t-1) k);lia.
    + change (t < cmp p (false::protect w xs) (fork leaf y) true) in high.
      rewrite GroupSkew.low_turn in high. pose proof (depth p w xs). lia.
  - destruct b;[change (t<4) in high;lia|].
    change (t < cmp p (false::protect w xs) (fork (fork a v) y) true) in high.
    rewrite GroupUniform.descend in high.
    cbn [length label recover bit_of next]. destruct k as [|k];f_equal.
    + apply (ih (fork a v) (t-1) 0);lia.
    + specialize (lead ltac:(lia)). apply (ih (fork a v) (t-1) k);lia.
Qed.

Lemma locate p k w xs u d : length w=k+5 ->
  k+10 < comparison p (protect w xs) u d ->
  label k (guess (k+5) u)=label k w.
Proof.
  intro len. destruct u as [|[|a b] [|v y]];destruct d;
    try (unfold comparison,hide,code;cbn [ShapeCross.fee ShapeCross.same Bool.eqb right_depth];lia).
  rewrite outside. intro high. rewrite <-len.
  change (label k (recover (length w) v)=label k w).
  apply (@walk p w xs v (k+8) k);lia.
Qed.

Theorem masked p k w xs s u d f : length w=k+5 -> length xs+p=23 ->
  label k (guess (k+5) u)<>label k w ->
  reply_at p (protect w xs) s u d f =
    ShapePadGame.ordinary p (length (protect w xs)) s u d f.
Proof.
  intros len tail ne.
  assert (bound : comparison p (protect w xs) u d <= k+10).
  { apply Nat.nlt_ge. intro high. apply ne. exact (@locate p k w xs u d len high). }
  assert (n : length (protect w xs)+p=k+29)
    by (unfold protect;rewrite length_app;cbn [length];lia).
  assert (cost0 : ShapeMixed.fee (hide p (protect w xs)) u 0 true true d =
      length (protect w xs)+p-18) by (rewrite GroupBinary.cost;unfold GroupBinary.floor;lia).
  assert (no : ShapeMixed.matches (hide p (protect w xs)) u true true d=false).
  { destruct (ShapeMixed.matches _ _ _ _ _) eqn:e;[|reflexivity].
    apply GroupBinary.hit in e as [price _]. unfold GroupBinary.limit in price. lia. }
  unfold reply_at. destruct s;[reflexivity| | |];rewrite ShapeMixAdmit.admission by discriminate;
    unfold budget;rewrite cost0,no;reflexivity.
Qed.

Print Assumptions depth.
Print Assumptions walk.
Print Assumptions locate.
Print Assumptions masked.
