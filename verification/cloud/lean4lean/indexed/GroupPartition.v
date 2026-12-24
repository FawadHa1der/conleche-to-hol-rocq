(** Each trial is constant on a single label and constant on the
    complement of that label. Either side can be empty. *)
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

Record test := ask_for {
  mode : style;
  proposal : tree;
  fibre_bit : bool;
  gas : nat
}.
Definition response p q w :=
  reply_at p w (mode q) (proposal q) (fibre_bit q) (gas q).
Definition rank q := gas q - 11.
Definition chosen n q := label (rank q) (guess n (proposal q)).

Lemma nine w v p u d : 9 <= comparison p w u d -> 9 <= comparison p v u d.
Proof.
  destruct u as [|[|a b] y];destruct d;
    unfold comparison,hide,code;cbn [ShapeCross.fee ShapeCross.same Bool.eqb right_depth];lia.
Qed.

Lemma except p w u d f : 24<=p -> floor p (length w)<=f -> 10<=f ->
  f<=comparison p w u d -> label (f-11) (guess (length w) u)=label (f-11) w.
Proof.
  intros pad lim ten high. unfold floor in lim.
  destruct u as [|[|a b] [|x y]];destruct d;
    try (unfold comparison,hide,code in high;
         cbn [ShapeCross.fee ShapeCross.same Bool.eqb right_depth] in high;lia).
  rewrite outside in high. unfold guess. cbn [inner].
  apply (@walk p w x true (f-3) (f-11));lia.
Qed.

Lemma same_answer p q w v : 24 <= p -> length w=length v ->
  (label (rank q) w = label (rank q) v \/
   (chosen (length w) q <> label (rank q) w /\ chosen (length v) q <> label (rank q) v)) ->
  response p q w = response p q v.
Proof.
  intros pad len agree. destruct q as [s u d f]. unfold response,rank,chosen in *.
  cbn [gas proposal mode fibre_bit] in *.
  assert (order : floor p (length w) <= f ->
    (f <= comparison p w u d <-> f <= comparison p v u d)).
  { intro le. destruct agree as [eq|[a b]].
    - split;apply same_cost;auto;try congruence.
    - destruct (le_dec 10 f) as [ten|low].
      + split;intro high;exfalso.
        * apply a. now apply (@except p w u d f).
        * apply b. apply (@except p v u d f);congruence.
      + unfold floor in le. assert (f=9) by lia. subst f. split;apply nine. }
  assert (different : w<>v -> limit p (length w)<=f ->
       ShapeMixed.matches (hide p w) u true true d=false /\
       ShapeMixed.matches (hide p v) u true true d=false).
  { intros ne large. destruct agree as [eq|[a b]].
    - unfold limit in large. rewrite !entire in eq by lia. contradiction.
    - split.
      + destruct (ShapeMixed.matches _ _ _ _ _) eqn:e;[|reflexivity].
        apply hit in e as [_ eq]. exfalso. apply a. now rewrite eq.
      + destruct (ShapeMixed.matches _ _ _ _ _) eqn:e;[|reflexivity].
        apply hit in e as [_ eq]. exfalso. apply b. now rewrite eq. }
  destruct (list_eq_dec Bool.bool_dec w v) as [->|ne];[reflexivity|].
  assert (cases : s=assumption \/ s<>assumption) by (destruct s;[left|right|right|right];congruence).
  destruct cases as [->|body];[reflexivity|].
  unfold reply_at. rewrite !ShapeMixAdmit.admission by assumption.
  assert (sync : (budget s (hide p w) u 0 true true d <=? f) =
                 (budget s (hide p v) u 0 true true d <=? f)).
  { unfold budget. rewrite !cost,<-len. apply Bool.eq_true_iff_eq. rewrite !Nat.leb_le. lia. }
  rewrite <-sync. destruct (_ <=? _) eqn:e;[|reflexivity].
  symmetry in sync. apply Nat.leb_le in sync,e. unfold budget in e,sync.
  destruct (le_dec (limit p (length w)) f) as [big|small].
  - destruct (different ne big) as [x y]. now rewrite x,y.
  - destruct (ShapeMixed.matches (hide p w) _ _ _ _) eqn:x;
      destruct (ShapeMixed.matches (hide p v) _ _ _ _) eqn:y;try reflexivity;
      try (apply hit in x;lia);apply hit in y;rewrite <-len in y;lia.
Qed.

Print Assumptions nine.
Print Assumptions except.
Print Assumptions same_answer.
