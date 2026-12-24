(** Count distinguishable classes on a single adaptive transcript. *)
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

Fixpoint fan n : list (list bool) :=
  match n with
  | 0 => [[]]
  | S j => [true] :: map (cons false) (fan j)
  end.

Fixpoint levels k r :=
  match k with
  | 0 => fan (S r)
  | S j => map (cons false) (levels j r) ++ map (cons true) (levels j r)
  end.

Lemma size_fan n : length (fan n) = S n.
Proof. induction n;[reflexivity|]. cbn [fan length]. now rewrite length_map,IHn. Qed.

Lemma size_levels k r : length (levels k r) = (r+2)*2^k.
Proof.
  induction k;cbn [levels].
  - rewrite size_fan. cbn [Nat.pow]. lia.
  - rewrite length_app,!length_map,IHk. cbn [Nat.pow]. nia.
Qed.

Lemma distinct_bit b (ws:list (list bool)) :
  NoDup ws -> NoDup (map (cons b) ws).
Proof.
  induction 1;cbn;constructor;auto.
  intro bad. apply in_map_iff in bad as [z [eq m]]. injection eq as ->. auto.
Qed.

Lemma distinct_fan n : NoDup (fan n).
Proof.
  induction n;cbn [fan].
  - constructor;[cbn;tauto|constructor].
  - constructor;[|now apply distinct_bit].
    intro bad. apply in_map_iff in bad as [z [eq _]]. discriminate.
Qed.

Lemma distinct k r : NoDup (levels k r).
Proof.
  induction k;cbn [levels];[apply distinct_fan|].
  apply NoDup_app;try now apply distinct_bit.
  intros e a b. apply in_map_iff in a as [x [<- _]],b as [y [bad _]]. discriminate.
Qed.

Lemma fan_preimage n v : In v (fan n) -> exists w, length w=n /\ label 0 w=v.
Proof.
  revert v. induction n as [|n ih];intros v;cbn [fan In].
  - intros [<-|[]]. exists [];auto.
  - intros [<-|hit].
    + exists (true::repeat false n). cbn [length label]. rewrite repeat_length. auto.
    + apply in_map_iff in hit as [u [<- member]].
      destruct (ih _ member) as [w [len <-]]. exists (false::w). cbn [length label]. auto.
Qed.

Lemma preimage k r v : In v (levels k r) ->
  exists w, length w=k+r+1 /\ label k w=v.
Proof.
  revert v. induction k as [|k ih];intros v;cbn [levels].
  - replace (0+r+1) with (S r) by lia. apply fan_preimage.
  - rewrite in_app_iff,!in_map_iff.
    intros [[u [<- m]]|[u [<- m]]];destruct (ih _ m) as [w [len <-]].
    + exists (false::w). cbn [length label]. split;[lia|reflexivity].
    + exists (true::w). cbn [length label]. split;[lia|reflexivity].
Qed.

Lemma masked p k w s u d f : length w <= k+5 -> k+29 <= length w + p ->
  label k (guess (length w) u) <> label k w ->
  reply_at p w s u d f = ShapePadGame.ordinary p (length w) s u d f.
Proof.
  intros len floor miss.
  assert (cheap : ShapeCross.fee (hide p w) u 0 true d <= k+10).
  { apply Nat.nlt_ge. intro high. apply miss. exact (@locate p k w u d len high). }
  assert (no : ShapeMixed.matches (hide p w) u true true d = false).
  { destruct (ShapeMixed.matches _ _ _ _ _) eqn:q;[|reflexivity].
    apply ShapeMixed.agrees in q as [_ [<- _]].
    exact (False_rect _ (miss (f_equal (label k) (decode_hide p w)))). }
  assert (cost : ShapeMixed.fee (hide p w) u 0 true true d = length w+p-18).
  { unfold ShapeMixed.fee,ShapeTarget.charge,hide in *.
    pose proof (parameters (w ++ repeat false p)).
    rewrite inference_fee,length_app,repeat_length. cbn [Bool.eqb]. lia. }
  unfold reply_at. destruct s;[reflexivity| | |];rewrite ShapeMixAdmit.admission by discriminate;
    unfold budget;rewrite cost,no;reflexivity.
Qed.

Lemma covers p k n m (t:strategy m) w : n <= k+5 -> k+29 <= n+p ->
  length w=n -> execute p t w=w ->
  In (label k w) (map (label k) (ShapePadGame.route p n t)).
Proof.
  intros len pad <-. induction t as [x|m s u d f kont ih].
  - cbn. intro eq. now left;rewrite eq.
  - cbn [ShapePadGame.route execute map].
    destruct (list_eq_dec Bool.bool_dec (label k (guess (length w) u)) (label k w)) as [eq|ne].
    + intros. now left.
    + rewrite (@masked p k w s u d f len pad ne). intro h. right. now apply ih.
Qed.

Theorem lower p k r m (t:strategy m) : r <= 4 -> 28 <= p+r ->
  solves_at p (k+r+1) t -> (r+2)*2^k <= S m.
Proof.
  intros small big ok.
  rewrite <-size_levels, <-(ShapePadGame.size p (k+r+1) t).
  rewrite <- (length_map (label k) (ShapePadGame.route p (k+r+1) t)).
  apply NoDup_incl_length;[apply distinct|].
  intros v mem. destruct (@preimage k r v mem) as [w [len <-]].
  apply covers;[lia|lia|exact len|now apply ok].
Qed.

Print Assumptions size_fan.
Print Assumptions size_levels.
Print Assumptions distinct_bit.
Print Assumptions distinct_fan.
Print Assumptions distinct.
Print Assumptions fan_preimage.
Print Assumptions preimage.
Print Assumptions masked.
Print Assumptions covers.
Print Assumptions lower.
