(** At a fixed fuel, a test cannot separate two members of its
    exceptional class. Increasing the fuel refines the partition. *)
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

Lemma refine j k w v : j <= k -> label k w = label k v -> label j w = label j v.
Proof.
  revert j k v. induction w as [|b w ih];intros j k [|a v] le eq;
    cbn [label] in *;try discriminate;try reflexivity.
  injection eq as -> tails. f_equal.
  destruct k as [|k].
  - assert (j=0) by lia. now subst j.
  - destruct j as [|j].
    + destruct a;[reflexivity|]. apply (ih 0 k v);[lia|exact tails].
    + apply (ih j k v);[lia|exact tails].
Qed.

Lemma entire k w : length w <= k -> label k w=w.
Proof.
  revert k. induction w as [|b w ih];intros [|k] sz;try reflexivity;cbn [length] in sz;try lia.
  cbn [label]. f_equal;apply ih;lia.
Qed.

Lemma descend p w u v d :
  cmp p (false::w) (fork u v) d = S (cmp p w u d).
Proof.
  change (S (if ShapeCross.same (inside p w) u true d
        then Nat.max (cmp p w u d) (ShapeCross.fee leaf v 0 true d)
        else cmp p w u d) = S (cmp p w u d)).
  destruct (ShapeCross.same _ _ _ _) eqn:eq;[|reflexivity].
  apply ShapeCross.agreement in eq as [<- <-]. unfold cmp.
  rewrite ShapeTarget.self_fee. pose proof (small v true).
  cbn [Bool.eqb]. lia.
Qed.

Lemma uniform p w v u d t k : length w=length v ->
  label k w=label k v -> 3+length w<=t -> t<=8+k ->
  t < cmp p w u d -> t < cmp p v u d.
Proof.
  revert v u t k. induction w as [|b w ih];intros [|a v] u t k len eq lim top high;
    cbn [length] in len,lim;try discriminate;try assumption.
  cbn [label] in eq. injection eq as -> eq. apply Nat.succ_inj in len.
  destruct u as [|x y];[pose proof (against_leaf p (a::w) d);cbn [length] in *;lia|].
  destruct a.
  - destruct x as [|x x'].
    + change (t < S (if Bool.eqb true d then Nat.max 8 (cmp p w y d) else 8)) in high.
      change (t < S (if Bool.eqb true d then Nat.max 8 (cmp p v y d) else 8)).
      destruct (Bool.eqb true d);[|lia].
      destruct k as [|k];[lia|]. destruct (lt_dec t 9);[lia|].
      pose proof (ih v y (t-1) k len eq ltac:(lia) ltac:(lia) ltac:(lia)). lia.
    + change (t < 4) in high. lia.
  - rewrite descend in high |- *.
    destruct k as [|k].
    + pose proof (ih v x (t-1) 0 len eq ltac:(lia) ltac:(lia) ltac:(lia)). lia.
    + pose proof (ih v x (t-1) k len eq ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma outside p w u v :
  comparison p w (fork leaf (fork u v)) true =
    S (Nat.max 8 (S (cmp p w u true))).
Proof.
  unfold comparison,hide,code,cmp,inside. cbn [ShapeCross.fee ShapeCross.same Bool.eqb].
  destruct (ShapeCross.same _ _ _ _) eqn:eq;[|reflexivity].
  apply ShapeCross.agreement in eq as [<- _].
  rewrite ShapeTarget.self_fee. destruct v;cbn [Bool.eqb];lia.
Qed.

Lemma same_cost p w v u d f : 24 <= p -> floor p (length w) <= f ->
  length w=length v -> label (f-11) w=label (f-11) v ->
  f <= comparison p w u d -> f <= comparison p v u d.
Proof.
  intros pad le len eq. unfold floor in le.
  destruct u as [|[|x y] [|r s]];destruct d;
    try (unfold comparison,hide,code;cbn [ShapeCross.fee ShapeCross.same Bool.eqb right_depth];lia).
  rewrite !outside. intros high. destruct (le_dec f 9);[lia|].
  pose proof (@uniform p w v r true (f-3) (f-11) len eq ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Print Assumptions refine.
Print Assumptions entire.
Print Assumptions descend.
Print Assumptions uniform.
Print Assumptions outside.
Print Assumptions same_cost.
