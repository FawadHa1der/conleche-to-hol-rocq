(** A closed formula for all word lengths from padding 24 on.
    Appending fixed zeros embeds any larger padding into a game with
    less padding, giving exponential bounds even with no padding. *)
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

Definition radius p n := Nat.min 4 (Nat.min n (28-p)).
Definition price_at p n :=
  match n with
  | 0 => 0
  | S j => let r:=radius p j in (r+2)*2^(j-r)-1
  end.

Theorem upper p n : exists t:strategy (price_at p n), solves_at p n t.
Proof.
  destruct n as [|j].
  - exists (finish []). intros [|b w] len;[reflexivity|discriminate].
  - cbn [price_at]. destruct (le_dec p 28) as [short|large].
    + set (r:=radius p j).
      assert (bounds : r <= 4 /\ p+r<=28 /\ r<=j) by (unfold r,radius;lia).
      replace (S j) with (j-r+r+1) by lia.
      apply GroupUpper.upper;lia.
    + assert (eq : radius p j = 0) by (unfold radius;lia).
      rewrite eq.
      replace ((0+2)*2^(j-0)-1) with (2^S j-1) by (cbn [Nat.pow];rewrite Nat.sub_0_r;lia).
      apply ShapePadGame.upper.
Qed.

Theorem lower p n m (t:strategy m) : 24 <= p ->
  solves_at p n t -> price_at p n <= m.
Proof.
  intros pad good. destruct n as [|j];[cbn;lia|].
  cbn [price_at]. set (r:=radius p j).
  destruct (le_dec 28 (p+r)) as [enough|notyet].
  - assert (bound : r<=4 /\ r<=j) by (unfold r,radius;lia).
    replace (S j) with (j-r+r+1) in good by lia.
    pose proof (@GroupLower.lower p (j-r) r m t ltac:(lia) enough good). lia.
  - assert (eq : r=j) by (unfold r,radius in *;lia).
    rewrite eq,Nat.sub_diag. cbn [Nat.pow]. pose proof (linear good). lia.
Qed.

Fixpoint idle n m (t:strategy m) : strategy (n+m) :=
  match n with
  | 0 => t
  | S j => ask assumption leaf true 0 (fun _ => idle j t)
  end.

Lemma ignored p n m (t:strategy m) w : execute p (idle n t) w = execute p t w.
Proof. induction n;cbn [idle execute];auto. Qed.

Theorem optimal p n m : 24 <= p ->
  ((exists t:strategy m, solves_at p n t) <-> price_at p n <= m).
Proof.
  intro pad. split;[intros [t yes];eapply lower;eauto|].
  intro fit. destruct (upper p n) as [t ok].
  replace m with (m-price_at p n+price_at p n) by lia.
  exists (idle _ t). intros w len. rewrite ignored. now apply ok.
Qed.

Fixpoint truncate n m (t:strategy m) : strategy m :=
  match t with
  | finish w => finish (firstn n w)
  | ask s u d f cont => ask s u d f (fun answer => truncate n (cont answer))
  end.

Lemma simulate n m (t:strategy m) p q w :
  execute (q+p) (truncate n t) w =
  firstn n (execute p t (w ++ repeat false q)).
Proof.
  induction t as [x|m s u d f cont ih];[reflexivity|].
  cbn [truncate execute]. rewrite ih.
  unfold reply_at,hide. rewrite repeat_app,app_assoc. reflexivity.
Qed.

Lemma transport p q n m (t:strategy m) : solves_at p (n+q) t ->
  solves_at (q+p) n (truncate n t).
Proof.
  intros ok w len. rewrite simulate,ok by (rewrite length_app,repeat_length;lia).
  rewrite firstn_app,len,Nat.sub_diag,firstn_all2 by lia. cbn [firstn]. now rewrite app_nil_r.
Qed.

Theorem exponential p k m (t:strategy m) : p<=24 ->
  solves_at p (k+29-p) t -> 6*2^k <= S m.
Proof.
  intros le good. replace (k+29-p) with (k+4+1+(24-p)) in good by lia.
  pose proof (@transport p (24-p) (k+4+1) m t good) as sim.
  apply (@GroupLower.lower (24-p+p) k 4 m (truncate (k+4+1) t) (le_n 4) ltac:(lia) sim).
Qed.

Corollary unpadded k m (t:strategy m) :
  solves_at 0 (k+29) t -> 6*2^k <= S m.
Proof. intro good. apply (@exponential 0 k m t);[lia|now rewrite Nat.sub_0_r]. Qed.

Print Assumptions lower.
Print Assumptions upper.
Print Assumptions ignored.
Print Assumptions optimal.
Print Assumptions simulate.
Print Assumptions transport.
Print Assumptions exponential.
Print Assumptions unpadded.
