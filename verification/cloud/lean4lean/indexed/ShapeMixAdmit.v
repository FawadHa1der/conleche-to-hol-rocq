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

Definition request s t u k c j b d :=
  submit s BodyChecks.fresh [] (statement u d) (gate t k c j b).

Theorem submit_value s t u k c j b d f : s <> assumption ->
  admit f ds (request s t u k c j b d) =
  if barrier s u <=? f then
    (_ <- check f ds [] empty_context (gate t k c j b) (statement u d) ;;
      Accept (put s u d t k c j b))
  else Decline OutOfFuel.
Proof.
  intro has. pose proof (GateAdmit.scope_of_read (ShapeDecl.term_read t k c j b)) as ok.
  destruct s;[contradiction| | | ]; unfold request,submit,admit,checked_constant,barrier;
    rewrite !header_check,ok.
  all: try rewrite proposition_check.
  all: destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (right_depth u))) f);try lia;reflexivity.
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
  intro h. rewrite (submit_value t u k c j b d f h), ShapeMixed.type_check.
  unfold budget, checked.
  destruct (Nat.leb_spec (barrier s u) f), (Nat.leb_spec (fee t u k c b d) f),
    (Nat.leb_spec (Nat.max (barrier s u) (fee t u k c b d)) f);try lia;
    destruct (matches t u c b d);reflexivity.
Qed.

Theorem acceptance s t u k c j b d f out : s <> assumption ->
  (admit f ds (request s t u k c j b d) = Accept out <->
    ShapeBridge.complete t k <= f /\ out = put s u d t k c j b /\ realizable out).
Proof.
  intro h. destruct (ShapeCross.same t u c d) eqn:e.
  - apply ShapeCross.agreement in e as [<- <-]. exact (ShapeBridge.admission_iff t k c j b c f out h).
  - rewrite (admission t u k c j b d f h). unfold matches. rewrite e,andb_false_r.
    split;[destruct (budget s t u k c b d <=? f);discriminate|].
    intros [_ [-> valid]]. apply (validate s u d t k c j b h) in valid as [<- [<- <-]].
    rewrite ShapeTarget.self,Bool.eqb_reflx in e. discriminate.
Qed.

Theorem accepted s tr E t u k c j b d f :
  s <> assumption -> chunks ds -> certified ds tr E ->
  ((exists out, admit f ds (request s t u k c j b d) = Accept out) <->
    ShapeBridge.complete t k <= f /\ VHasType E 0 [] (ShapeDecl.term t k c j b) (ShapeDecl.header u d)).
Proof.
  intros h ok cert. rewrite (ShapeDeclApart.cross_type ok cert),<-(validate s u d t k c j b h).
  setoid_rewrite (acceptance t u k c j b d f _ h).
  split;[intros [out [le [-> valid]]];auto|intros [le valid];exists (put s u d t k c j b);auto].
Qed.

Theorem one_header u w d f :
  admit f ds (request opaque (ShapeHistoryWords.code w) (ShapeHistoryWords.code u) 0 d 0 d d)
    = Accept (ShapeHistoryWords.sample [] u d w) <->
    12 + length w <= f /\ w = u.
Proof.
  rewrite (@acceptance opaque _ _ _ _ _ _ _ _ _ ltac:(discriminate)).
  change (ShapeBridge.complete (ShapeHistoryWords.code w) 0 <= f /\
    ShapeHistoryWords.sample [] u d w = ShapeHistoryWords.sample [] u d w /\
    realizable (put opaque (ShapeHistoryWords.code u) d (ShapeHistoryWords.code w) 0 d 0 d) <-> 12+length w <= f /\ w=u).
  rewrite (validate opaque _ _ _ _ _ _ _ ltac:(discriminate)).
  unfold ShapeBridge.complete. rewrite (proj1 (proj2 (ShapeHistoryWords.parameters w))).
  split;[intros [le [_ [eq _]]];split;[lia|now apply ShapeHistoryWords.unique]|].
  intros [le ->]. repeat split;auto;lia.
Qed.

Theorem delay n b j f :
  let u := ShapeAlphaTwins.right_comb (S n) in
  let x := gate leaf 0 b j b in
  let y := gate u 0 b j b in
  defeq f ds [] empty_context x (arm u b) =
     (if 5 <=? f then Accept false else Decline OutOfFuel) /\
  defeq f ds [] empty_context y (arm leaf b) =
     (if 5+n <=? f then Accept false else Decline OutOfFuel) /\
  check_defeq f ds [] empty_context x (arm u b) =
     (if 9 <=? f then Reject TypeMismatch else Decline OutOfFuel) /\
  admit f ds (request opaque leaf u 0 b j b b) =
     (if 9 <=? f then Reject TypeMismatch else Decline OutOfFuel) /\
  admit f ds (request theorem leaf u 0 b j b b) =
     (if Nat.max 9 (2+n) <=? f then Reject TypeMismatch else Decline OutOfFuel).
Proof.
  cbv zeta. rewrite !ShapeRaw.cross,ShapeMixed.checked_equality.
  rewrite !admission by discriminate.
  assert (spine : right_depth (ShapeAlphaTwins.right_comb n) = n)
    by exact (proj2 (ShapeAlphaTwins.right n)).
  unfold budget,equality,checked,fee,matches,ShapeTarget.charge.
  rewrite Bool.eqb_reflx. cbn [barrier ShapeAlphaTwins.right_comb ShapeCross.same
    ShapeCross.fee right_depth andb]. rewrite spine.
  change (price leaf 0) with 9.
  replace (Nat.max (S (3+n)) (3+S n)) with (4+n) by lia.
  replace (Nat.max (Nat.max 2 (S (S n))) (Nat.max 9 (Nat.max (S 3) (3+0))))
    with (Nat.max 9 (2+n)) by lia.
  repeat split;try reflexivity. change ((_ <- (if 9 <=? f then @Reject unit TypeMismatch else Decline OutOfFuel) ;;
      if 5 <=? f then Accept tt else Decline OutOfFuel) =
      if 9 <=? f then Reject TypeMismatch else Decline OutOfFuel).
  destruct (9 <=? f); reflexivity.
Qed.

Print Assumptions submit_value.
Print Assumptions admission.
Print Assumptions acceptance.
Print Assumptions accepted.
Print Assumptions one_header.
Print Assumptions delay.
