(** At most one exception per trial from 28 common turns on.
    The matching batch upper bound works for every suffix length. *)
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

Definition ordinary p n s u d f : result environment :=
  match s with
  | assumption => reply_at p [] assumption u d f
  | _ => if Nat.max (barrier s u) (n+p-18) <=? f
         then Reject TypeMismatch else Decline OutOfFuel
  end.

Lemma irrelevant p w u d : 28 <= p -> guess (length w) u <> w ->
  ShapeMixed.matches (hide p w) u true true d = false /\
  ShapeMixed.fee (hide p w) u 0 true true d = length w+p-18.
Proof.
  intros pad miss.
  assert (bound : ShapeCross.fee (hide p w) u 0 true d <= 9+length w).
  { apply Nat.nlt_ge. intro high. apply miss. exact (@deep p w u d high). }
  split.
  - destruct (ShapeMixed.matches _ _ _ _ _) eqn:q;[|reflexivity].
    apply ShapeMixed.agrees in q as [_ [<- _]]. exact (False_rect _ (miss (decode_hide p w))).
  - unfold ShapeMixed.fee,ShapeTarget.charge,hide in *.
    pose proof (parameters (w ++ repeat false p)).
    rewrite inference_fee,length_app,repeat_length. cbn [Bool.eqb]. lia.
Qed.

Lemma masked p w s u d f : 28 <= p -> guess (length w) u <> w ->
  reply_at p w s u d f = ordinary p (length w) s u d f.
Proof.
  intros pad ne. destruct (@irrelevant p w u d pad ne) as [no price].
  unfold reply_at. destruct s;[reflexivity| | |];rewrite ShapeMixAdmit.admission by discriminate;
    unfold budget;rewrite price,no;reflexivity.
Qed.

Fixpoint route p n m (t:strategy m) :=
  match t with
  | finish x => [x]
  | ask s u d f kont => guess n u :: route p n (kont (ordinary p n s u d f))
  end.

Lemma size p n m (t:strategy m) : length (route p n t) = S m.
Proof. induction t;cbn [route length];auto. Qed.

Lemma covers p n m (t:strategy m) w :
  28 <= p -> length w = n -> execute p t w = w -> In w (route p n t).
Proof.
  intros pad <-. induction t as [x|m s u d f kont ih].
  - cbn. auto.
  - cbn [route execute]. destruct (list_eq_dec Bool.bool_dec (guess (length w) u) w) as [->|ne].
    + intro. now left.
    + rewrite masked by assumption. intro h. right. now apply ih.
Qed.

Theorem lower p n m (t:strategy m) : 28 <= p -> solves_at p n t -> 2^n <= S m.
Proof.
  intros pad ok. assert (uniq : NoDup (words n)).
  { pose proof (@ShapeHistoryWords.separate _ n (@id (list bool)) (fun _ _ h => h)) as H.
    now rewrite map_id in H. }
  rewrite <-ShapeHistoryWords.count, <-(size p n t).
  apply NoDup_incl_length;[exact uniq|].
  intros w a. apply ShapeHistoryWords.coverage in a. now apply covers;auto.
Qed.

(** A fixed batch. Save the most recently accepted label and keep
    the initial default if all queries fail. *)
Fixpoint batch p n (ws:list (list bool)) (default:list bool) : strategy (length ws) :=
  match ws as z return strategy (length z) with
  | [] => finish default
  | v::r => ask opaque (hide p v) true (12+n+p)
      (fun answer => batch p n r (match answer with Accept _ => v | _ => default end))
  end.

Theorem found p n w ws default : length w = n -> w = default \/ In w ws ->
  execute p (batch p n ws default) w = w.
Proof.
  intro len. revert default. induction ws as [|v r ih];intros z mem.
  - cbn in *. intuition congruence.
  - cbn [batch execute]. apply ih.
    pose proof (@reveals p w v (12+n+p) ltac:(lia)) as spec.
    destruct (reply_at p w opaque (hide p v) true (12+n+p)) eqn:eq.
    + left. apply spec. eauto.
    + assert (ne : w <> v) by (rewrite <-spec;intros [x h];discriminate).
      cbn [In] in mem. intuition congruence.
    + assert (ne : w <> v) by (rewrite <-spec;intros [x h];discriminate).
      cbn [In] in mem. intuition congruence.
Qed.

Theorem upper p n : exists t:strategy (2^n - 1), solves_at p n t.
Proof.
  pose proof (ShapeHistoryWords.count n) as cnt.
  pose proof (ShapeHistoryWords.coverage n) as cases.
  destruct (words n) as [|v ws].
  - cbn in cnt. exfalso. apply (Nat.pow_nonzero 2 n ltac:(lia)). now symmetry.
  - cbn [length] in cnt. replace (2^n-1) with (length ws) by lia.
    exists (batch p n ws v). intros w len. apply found;[exact len|].
    apply (cases w) in len. cbn [In] in len. intuition congruence.
Qed.


Theorem threshold p :
  (forall n m (t:strategy m), solves_at p n t -> 2^n <= S m) <-> 28 <= p.
Proof.
  split.
  - intro all. destruct (le_dec p 27) as [le|gt];[|lia].
    pose proof (all 2 2 (ShapeTwo.two p) (ShapeTwo.solves_two le)). cbn in *. lia.
  - intros pad n m t. apply lower;assumption.
Qed.

Print Assumptions irrelevant.
Print Assumptions masked.
Print Assumptions size.
Print Assumptions covers.
Print Assumptions lower.
Print Assumptions found.
Print Assumptions upper.
Print Assumptions threshold.
