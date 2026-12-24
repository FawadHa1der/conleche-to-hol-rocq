(** Even the full admission result has at most two possible answers
    for a fixed length and trial. An accept forces enough fuel to
    resolve every other body, including those of unrelated shapes. *)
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

Definition comparison p w u d := ShapeCross.fee (hide p w) u 0 true d.
Definition floor p n := Nat.max 9 (n+p-18).
Definition limit p n := 12+n+p.

Lemma cap t u d : ShapeCross.fee t u 0 true d <= 8+depth t.
Proof.
  revert u. induction t as [|a ia b ib];intros [|x y];cbn [ShapeCross.fee depth];try lia.
  - pose proof (extremes b). lia.
  - specialize (ia x). specialize (ib y). destruct (ShapeCross.same _ _ _ _);lia.
Qed.

Lemma cost p w u d :
  ShapeMixed.fee (hide p w) u 0 true true d =
  Nat.max (floor p (length w)) (S (comparison p w u d)).
Proof.
  unfold ShapeMixed.fee,ShapeTarget.charge,comparison,hide,floor.
  rewrite inference_fee,length_app,repeat_length.
  rewrite (proj2 (proj2 (proj2 (parameters (w++repeat false p))))).
  cbn [Bool.eqb]. lia.
Qed.

Lemma ceiling p w u d : ShapeMixed.fee (hide p w) u 0 true true d <= limit p (length w).
Proof.
  rewrite cost. unfold floor,limit,comparison,hide.
  pose proof (cap (code (w++repeat false p)) u d) as c.
  rewrite (proj1 (proj2 (parameters (w++repeat false p)))),length_app,repeat_length in c. lia.
Qed.

Lemma hit p w u d : ShapeMixed.matches (hide p w) u true true d = true ->
  ShapeMixed.fee (hide p w) u 0 true true d = limit p (length w) /\
  guess (length w) u = w.
Proof.
  rewrite ShapeMixed.agrees. intros [_ [<- <-]]. split;[|exact (decode_hide p w)].
  rewrite cost. unfold comparison,hide,limit,floor. rewrite ShapeTarget.self_fee.
  rewrite (proj1 (proj2 (parameters (w++repeat false p)))),length_app,repeat_length.
  cbn [Bool.eqb]. lia.
Qed.

Lemma two p n s u d f :
  exists a b:result environment, forall w, length w=n ->
    reply_at p w s u d f = a \/ reply_at p w s u d f = b.
Proof.
  assert (cases : s=assumption \/ s<>assumption) by (destruct s;[left|right|right|right];congruence).
  destruct cases as [->|body].
  - exists (reply_at p [] assumption u d f),(Decline OutOfFuel). intros;left;reflexivity.
  - destruct (le_dec (limit p n) f) as [big|small].
    + destruct (le_dec (barrier s u) f) as [ok|bad].
      * set (v:=guess n u).
        exists (Accept (put s u d (hide p v) 0 true 0 true)),(Reject TypeMismatch).
        intros w <-. unfold reply_at. rewrite ShapeMixAdmit.admission by assumption.
        unfold budget. rewrite (proj2 (Nat.leb_le _ _) (Nat.max_lub _ _ _ ok
          (Nat.le_trans _ _ _ (ceiling p w u d) big))).
        destruct (ShapeMixed.matches _ _ _ _ _) eqn:e;[left|now right].
        apply hit in e as [_ e]. unfold v. now rewrite e.
      * exists (Decline OutOfFuel),(Reject TypeMismatch). intros w len.
        unfold reply_at. rewrite ShapeMixAdmit.admission by assumption.
        unfold budget. destruct (Nat.leb_spec (Nat.max (barrier s u) (ShapeMixed.fee (hide p w) u 0 true true d)) f);[lia|now left].
    + exists (Decline OutOfFuel),(Reject TypeMismatch). intros w <-.
      unfold reply_at. rewrite ShapeMixAdmit.admission by assumption. unfold budget.
      destruct (Nat.leb_spec (Nat.max (barrier s u) (ShapeMixed.fee (hide p w) u 0 true true d)) f);[|now left].
      destruct (ShapeMixed.matches _ _ _ _ _) eqn:e;[|now right]. apply hit in e. lia.
Qed.

Lemma capacity p n m (t:strategy m) : exists ws, length ws=2^m /\
  forall w, length w=n -> In (execute p t w) ws.
Proof.
  induction t as [x|m s u d f cont ih].
  - exists [x]. cbn;auto.
  - destruct (two p n s u d f) as [a [b answers]].
    destruct (ih a) as [l [len left]], (ih b) as [r [size right]].
    exists (l++r). split;[rewrite length_app,len,size;cbn [Nat.pow];lia|].
    intros w h. cbn [execute]. apply in_app_iff.
    destruct (answers w h) as [-> | ->];auto.
Qed.

Theorem linear p n m (t:strategy m) : solves_at p n t -> n <= m.
Proof.
  intro ok. destruct (capacity p n t) as [ws [size out]].
  assert (uniq : NoDup (words n)).
  { pose proof (@ShapeHistoryWords.separate _ n (@id (list bool)) (fun _ _ h => h)) as H.
    now rewrite map_id in H. }
  apply (Nat.pow_le_mono_r_iff 2 n m ltac:(lia)).
  rewrite <-ShapeHistoryWords.count,<-size. apply NoDup_incl_length;[exact uniq|].
  intros w mem. apply ShapeHistoryWords.coverage in mem. rewrite <- (ok w mem). apply out,mem.
Qed.

Print Assumptions cap.
Print Assumptions cost.
Print Assumptions ceiling.
Print Assumptions hit.
Print Assumptions two.
Print Assumptions capacity.
Print Assumptions linear.
