(** One unit below the clean prefix threshold, a wrong turn
    can only time out if the whole remaining word goes right. *)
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

Definition probe p z r w :=
  reply_at p w opaque (hide p (z++repeat true (S r))) true (length z+r+6) =
    Decline OutOfFuel.

Lemma run p xs : right_depth (inside p xs) = S (length xs) <->
  xs = repeat true (length xs).
Proof.
  split.
  - intro h. apply (@GroupSixUpper.longest p xs). lia.
  - intro h. replace xs with (repeat true (length xs)) at 1 by congruence.
    generalize (length xs). intro n. induction n as [|n ih].
    + destruct p;reflexivity.
    + change (S (right_depth (inside p (repeat true n))) = S (S n)). now rewrite ih.
Qed.


Lemma along p a z xs v :
  length a=length z -> length xs=6 ->
  let high := length z+8 < cmp p (a++xs) (inside p (z++v)) true in
  (a=z -> (high <-> 8 < cmp p xs (inside p v) true)) /\
  (a<>z -> high -> xs=repeat true 6).
Proof.
  intros len size. revert a len.
  induction z as [|b z ih];intros [|c a] len;cbn [length] in len;try lia.
  - cbn [length app Nat.add]. split;[tauto|congruence].
  - injection len as len. cbn [length app Nat.add]. cbv zeta.
    destruct (Bool.bool_dec c b) as [->|diff].
    + rewrite GroupProbe.through by lia. destruct (ih a len) as [eq ne].
      split;[intro h;apply eq;congruence|intro h;apply ne;congruence].
    + split;[congruence|intros _ high].
      destruct c,b;try congruence;[rewrite GroupProbe.other in high;lia|].
      rewrite GroupProbe.crossed in high.
      pose proof (short p (a++xs)) as bound.
      assert (n : length (a++xs)=length z+6) by (rewrite length_app;lia).
      assert (long : a++xs=repeat true (length (a++xs))) by (apply (@run p);lia).
      rewrite length_app,size,repeat_app in long.
      apply (f_equal (skipn (length a))) in long.
      rewrite !skipn_app,repeat_length,!Nat.sub_diag,skipn_all,(skipn_all2 (repeat true (length a))) in long
        by (rewrite repeat_length;lia). exact long.
Qed.

Lemma zeroes p i xs v :
  cmp p (repeat false i++xs) (inside p (repeat false i++v)) true =
    i + cmp p xs (inside p v) true.
Proof.
  induction i as [|i ih];[reflexivity|]. cbn [repeat app Nat.add].
  change (cmp p (false::repeat false i++xs)
    (fork (inside p (repeat false i++v)) leaf) true = S (i+cmp p xs (inside p v) true)).
  now rewrite descend,ih.
Qed.

Definition stem z i := z++repeat false i.

Lemma spill p a z i x xs r : p<=23 -> length a=length z ->
  i+r=5 -> 1<=r -> length xs=r ->
  let hit := probe p (stem z i) r (stem a i++x::xs) in
  (a=z -> (hit <-> x=true \/ xs=repeat true r)) /\
  (a<>z -> hit -> repeat false i++x::xs=repeat true 6).
Proof.
  intros pad len sum pos <-. unfold probe,stem. cbv zeta.
  rewrite length_app,repeat_length,<-!app_assoc.
  replace (length z+i+length xs+6) with (length z+11) by lia.
  assert (size : length (repeat false i++x::xs)=6) by (rewrite length_app,repeat_length;cbn [length];lia).
  rewrite GroupProbe.cutoff by (rewrite length_app;lia).
  destruct (@along p a z (repeat false i++x::xs) (repeat false i++repeat true (S (length xs)))
    len size) as [eq ne].
  split;[intro same;rewrite (eq same),zeroes|exact ne].
  cbn [repeat]. destruct x.
  - change (8 < i+S (Nat.max 8 (cmp p xs (inside p (repeat true (length xs))) true)) <->
      true=true \/ xs=repeat true (length xs)). intuition lia.
  - rewrite GroupProbe.crossed. rewrite <-(@run p xs). pose proof (short p xs).
    split;[intro;right;lia|intros [bad|h];[discriminate|lia]].
Qed.

Print Assumptions run.
Print Assumptions along.
Print Assumptions zeroes.
Print Assumptions spill.
