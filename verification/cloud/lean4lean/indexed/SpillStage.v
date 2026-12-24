(** A miss on every prefix fixes a zero and excludes an all-ones
    tail. Thereafter no other prefix can cause a timeout. *)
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
From Joint Require Import SpillProbe.
From Joint Require Import SpillRound.

Definition stage k i r w :=
  exists a ys, length a=k /\ length ys=S r /\ w=stem a i++ys /\
    (0<i -> ys<>repeat true (S r)).

Lemma size k i r w : stage k i r w -> length w=k+i+S r.
Proof.
  intros [a [ys [la [ly [-> _]]]]]. unfold stem. rewrite !length_app,repeat_length. lia.
Qed.

Lemma misses p k i r w : p<=23 -> i+S r=5 -> stage k i (S r) w ->
  (forall z, In z (words k) -> ~probe p (stem z i) (S r) w) ->
  stage k (S i) r w.
Proof.
  intros pad sum [a [ys [la [ly [-> _]]]]] all.
  destruct ys as [|x xs];[discriminate|]. cbn [length] in ly. injection ly as len.
  specialize (all a (proj2 (ShapeHistoryWords.coverage _ _) la)).
  rewrite (proj1 (@spill p a a i x xs (S r) pad eq_refl sum ltac:(lia) len) eq_refl) in all.
  destruct x;[tauto|]. exists a,xs. split;[exact la|]. split;[exact len|].
  split;[|tauto]. unfold stem. replace (S i) with (i+1) by lia.
  now rewrite repeat_app,<-!app_assoc.
Qed.

Definition local_hit z r w :=
  w=z++false::repeat true r \/
  exists xs, length xs=r /\ xs<>repeat true r /\ w=z++true::xs.

Lemma recent p k i r z w : p<=23 -> i+r=5 -> 0<i -> 1<=r ->
  length z=k -> stage k i r w -> probe p (stem z i) r w ->
  local_hit (stem z i) r w.
Proof.
  intros pad sum later pos lz [a [ys [la [ly [-> notall]]]]] hit.
  destruct ys as [|x xs];[discriminate|]. cbn [length] in ly. injection ly as len.
  destruct (@spill p a z i x xs r pad ltac:(lia) sum pos len) as [same other].
  destruct (list_eq_dec Bool.bool_dec a z) as [->|apart].
  - apply (same eq_refl) in hit. specialize (notall later).
    destruct x.
    + right. exists xs. split;[exact len|]. split;[intro eq;apply notall;now rewrite eq|reflexivity].
    + left. destruct hit as [bad| ->];[discriminate|reflexivity].
  - specialize (other apart hit). destruct i;[lia|discriminate].
Qed.

Lemma local_round p r z m : p<=23 -> 1<=r -> r<=4 -> 2*r<=S m ->
  wins p m (local_hit z r).
Proof.
  intros pad pos lim room.
  set (v:=z++false::repeat true r).
  assert (len : forall w, local_hit z r w -> length w=length z+S r).
  { intros w [->|[xs [l [_ ->]]]];rewrite length_app;cbn [length];[rewrite repeat_length|];lia. }
  destruct m as [|m];[lia|].
  change (wins p (length [v]+m) (local_hit z r)).
  apply (@test_list p m (length z+S r) [v] _ len).
  destruct (Nat.eq_dec r 1) as [->|diff].
  - exists (PairUpper.keep p m (z++[true;false])).
    intros w [[eq|[xs [l [cold ->]]]] miss].
    + exfalso. apply miss. left. symmetry. exact eq.
    + rewrite PairUpper.retained.
      destruct xs as [|[] [|y ys]];try discriminate;[exfalso;apply cold|];reflexivity.
  - exists (GroupUpper.read_bits p r m (z++[true])).
    intros w [[eq|[xs [l [cold ->]]]] miss].
    + exfalso. apply miss. left. symmetry. exact eq.
    + replace (z++true::xs) with ((z++[true])++xs) by now rewrite <-app_assoc.
      apply GroupUpper.learned;lia.
Qed.

Print Assumptions size.
Print Assumptions misses.
Print Assumptions recent.
Print Assumptions local_round.
