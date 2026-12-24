(** The oracle admits a proposed body at a trial header. Always start
    from the same history. An answer includes the entire returned
    environment on success or the actual reason for rejection. *)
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

Definition reply w s u d f :=
  admit f ds (request s (tree_of w) u 0 true 0 true d).

Definition standard n s u d f : result environment :=
  match s with
  | assumption => reply [] assumption u d f
  | _ => if Nat.max (barrier s u) (12+n) <=? f
         then Reject TypeMismatch else Decline OutOfFuel
  end.

Lemma exception w s u d f : guess (length w) u <> w ->
  reply w s u d f = standard (length w) s u d f.
Proof.
  intro ne. destruct (blind d ne) as [no price].
  unfold reply. destruct s;[reflexivity| | |];rewrite ShapeMixAdmit.admission by discriminate;
    unfold budget;rewrite price,no;reflexivity.
Qed.

Lemma reveal w v f : 42+length w <= f ->
  ((exists out, reply w opaque (tree_of v) true f = Accept out) <-> w = v).
Proof.
  intro hi. unfold reply. split.
  - intros [out yes]. apply ShapeMixAdmit.acceptance in yes;[|discriminate].
    destruct yes as [_ [-> good]]. apply (validate opaque _ _ _ _ _ _ _ ltac:(discriminate))
      in good as [same _].
    rewrite <- (decoding w),same. apply ShapeHistoryWords.unique in same.
    unfold padded in same. apply app_inv_tail in same. subst w. exact (decoding v).
  - intros <-. exists (put opaque (tree_of w) true (tree_of w) 0 true 0 true).
    apply ShapeMixAdmit.acceptance;[discriminate|].
    rewrite (validate opaque _ _ _ _ _ _ _ ltac:(discriminate)),(proj2 (proj2 (params w))). auto.
Qed.

Inductive strategy : nat -> Type :=
| finish (w:list bool) : strategy 0
| ask {n} (s:style) (u:tree) (d:bool) (f:nat)
    (kont:result environment -> strategy n) : strategy (S n).

Fixpoint run n (t:strategy n) w :=
  match t with
  | finish x => x
  | ask s u d f kont => run (kont (reply w s u d f)) w
  end.

Definition solves n m (t:strategy m) :=
  forall w, length w = n -> run t w = w.

Fixpoint path n m (t:strategy m) :=
  match t with
  | finish x => [x]
  | ask s u d f kont => guess n u :: path n (kont (standard n s u d f))
  end.

Lemma size n m (t:strategy m) : length (path n t) = S m.
Proof. induction t;cbn [path length];auto. Qed.

Lemma covers n m (t:strategy m) w :
  length w = n -> run t w = w -> In w (path n t).
Proof.
  intros <-. induction t as [x|m s u d f kont ih].
  - cbn. auto.
  - cbn [path run]. destruct (list_eq_dec Bool.bool_dec (guess (length w) u) w) as [->|ne].
    + intro. now left.
    + rewrite exception by exact ne. intro h. right. now apply ih.
Qed.

Theorem lower n m (t:strategy m) : solves n t -> 2^n <= S m.
Proof.
  intro ok. assert (uniq : NoDup (words n)).
  { pose proof (@ShapeHistoryWords.separate _ n (@id (list bool)) (fun _ _ h => h)) as H.
    now rewrite map_id in H. }
  rewrite <-ShapeHistoryWords.count, <-(size n t).
  apply NoDup_incl_length;[exact uniq|].
  intros w a. apply ShapeHistoryWords.coverage in a. now apply covers;auto.
Qed.

(** A fixed batch. Save the most recently accepted label and keep
    the initial default if all queries fail. *)
Fixpoint batch n (ws:list (list bool)) (default:list bool) : strategy (length ws) :=
  match ws as z return strategy (length z) with
  | [] => finish default
  | v::r => ask opaque (tree_of v) true (42+n)
      (fun answer => batch n r (match answer with Accept _ => v | _ => default end))
  end.

Theorem found n w ws default : length w = n -> w = default \/ In w ws ->
  run (batch n ws default) w = w.
Proof.
  intro len. revert default. induction ws as [|v r ih];intros z mem.
  - cbn in *. intuition congruence.
  - cbn [batch run]. apply ih.
    pose proof (@reveal w v (42+n) ltac:(lia)) as spec.
    destruct (reply w opaque (tree_of v) true (42+n)) eqn:eq.
    + left. apply spec. eauto.
    + assert (ne : w <> v) by (rewrite <-spec;intros [x h];discriminate).
      cbn [In] in mem. intuition congruence.
    + assert (ne : w <> v) by (rewrite <-spec;intros [x h];discriminate).
      cbn [In] in mem. intuition congruence.
Qed.

Theorem upper n : exists t:strategy (2^n - 1), solves n t.
Proof.
  pose proof (ShapeHistoryWords.count n) as cnt.
  pose proof (ShapeHistoryWords.coverage n) as cases.
  destruct (words n) as [|v ws].
  - cbn in cnt. exfalso. apply (Nat.pow_nonzero 2 n ltac:(lia)). now symmetry.
  - cbn [length] in cnt. replace (2^n-1) with (length ws) by lia.
    exists (batch n ws v). intros w len. apply found;[exact len|].
    apply (cases w) in len. cbn [In] in len. intuition congruence.
Qed.

Print Assumptions exception.
Print Assumptions reveal.
Print Assumptions size.
Print Assumptions covers.
Print Assumptions lower.
Print Assumptions found.
Print Assumptions upper.
