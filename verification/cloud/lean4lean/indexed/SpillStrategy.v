(** The five-bit prefix test fails. Use the extra timeouts to
    exclude entire tails and recover the exact cost at padding 23. *)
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
From Joint Require Import SpillStage.

Lemma first p k z : p<=23 -> 1<=k -> length z=k ->
  wins p (5*2^k-1) (fun w => stage k 0 5 w /\ probe p (stem z 0) 5 w).
Proof.
  intros pad many lz.
  set (hot := map (fun a => a++repeat true 5) (words (S k))).
  assert (enough : length hot+5<=5*2^k-1).
  { unfold hot. rewrite length_map,ShapeHistoryWords.count,Nat.pow_succ_r by lia.
    pose proof (Nat.pow_le_mono_r 2 1 k ltac:(lia) many) as min2. change (2<=2^k) in min2. lia. }
  eapply weaken;[exact enough| |intros w h;exact h].
  apply (@test_list p 5 (k+6) hot).
  - intros w [st _]. pose proof (SpillStage.size st). lia.
  - exists (GroupUpper.read_bits p 5 5 (z++[true])).
    intros w [[[a [ys [la [ly [-> _]]]]] hit] cold].
    destruct ys as [|x xs];[discriminate|]. cbn [length] in ly. injection ly as len.
    assert (diff : xs<>repeat true 5).
    { intros ->. apply cold. unfold hot. apply in_map_iff. exists (stem a 0++[x]).
      split;[now rewrite <-app_assoc|]. apply ShapeHistoryWords.coverage.
      unfold stem. rewrite !length_app,repeat_length. cbn [length]. lia. }
    destruct (@spill p a z 0 x xs 5 pad ltac:(lia) eq_refl ltac:(lia) len) as [eq ne].
    destruct (list_eq_dec Bool.bool_dec a z) as [->|apart].
    + apply (eq eq_refl) in hit. destruct hit as [->|bad];[|contradiction].
      unfold stem. cbn [repeat]. rewrite app_nil_r.
      replace (z++true::xs) with ((z++[true])++xs) by now rewrite <-app_assoc.
      apply GroupSixUpper.last_five;lia.
    + specialize (ne apart hit). change (x::xs=true::repeat true 5) in ne.
      injection ne as _ bad. contradiction.
Qed.

Lemma finish_zero p k i : wins p (2^k-1) (stage k (S i) 0).
Proof.
  set (tails:=map (fun z => stem z (S i)++[false]) (words k)).
  assert (ct : length tails=2^k) by (unfold tails;now rewrite length_map,ShapeHistoryWords.count).
  assert (cover : forall w, stage k (S i) 0 w -> In w tails).
  { intros w [a [ys [la [ly [-> ne]]]]]. specialize (ne ltac:(lia)).
    destruct ys as [|[] [|b ys]];try discriminate;[contradiction|].
    unfold tails. apply in_map_iff. exists a. split;[reflexivity|now apply ShapeHistoryWords.coverage]. }
  destruct tails as [|v vs];cbn [length] in ct.
  - exfalso. apply (Nat.pow_nonzero 2 k ltac:(lia)). now symmetry.
  - replace (2^k-1) with (length vs) by lia.
    exists (ShapePadGame.batch p (k+S i+1) vs v).
    intros w ok. apply ShapePadGame.found;[exact (SpillStage.size ok)|].
    destruct (cover w ok);[left;symmetry|right];assumption.
Qed.

Theorem phases p k i r : p<=23 -> 1<=k -> i+r=5 ->
  wins p ((r+1)*2^k-1) (stage k i r).
Proof.
  intros pad many. revert i. induction r as [|r ih];intros i sum.
  - destruct i;[lia|]. replace ((0+1)*2^k-1) with (2^k-1) by lia. apply finish_zero.
  - pose proof (Nat.pow_le_mono_r 2 1 k ltac:(lia) many) as minimum. change (2<=2^k) in minimum.
    replace ((S r+1)*2^k-1) with (length (words k)+((r+1)*2^k-1))
      by (rewrite ShapeHistoryWords.count;nia).
    apply (@round p k i (S r));[intros z m;now apply ShapeHistoryWords.coverage| |].
    + intros z mem. apply ShapeHistoryWords.coverage in mem.
      destruct (Nat.eq_dec i 0) as [->|later].
      * assert (r=4) by lia. subst r. apply first;assumption.
      * eapply weaken;[apply le_n|apply (@local_round p (S r) (stem z i));try lia;nia|].
        intros w [st hit]. exact (@recent p k i (S r) z w pad sum ltac:(lia) ltac:(lia) mem st hit).
    + eapply weaken;[apply le_n|apply (ih (S i));lia|].
      intros w [st no]. exact (@misses p k i r w pad sum st no).
Qed.

Theorem upper p k : p<=23 -> 1<=k ->
  exists t:strategy (6*2^k-1), solves_at p (k+6) t.
Proof.
  intros pad many. destruct (@phases p k 0 5 pad many eq_refl) as [t ok].
  exists t. intros w len. apply ok. exists (firstn k w),(skipn k w).
  unfold stem. cbn [repeat]. rewrite app_nil_r,length_firstn,length_skipn,firstn_skipn.
  repeat split;lia.
Qed.

Theorem optimal k m : 1<=k ->
  ((exists t:strategy m, solves_at 23 (k+6) t) <-> 6*2^k-1<=m).
Proof.
  intro many. split.
  - intros [t ok]. replace (k+6) with (k+29-23) in ok by lia.
    pose proof (@GroupOptimum.exponential 23 k m t ltac:(lia) ok). lia.
  - intro fit. destruct (@upper 23 k ltac:(lia) many) as [t ok].
    replace m with (m-(6*2^k-1)+(6*2^k-1)) by lia.
    exists (GroupOptimum.idle _ t). intros w len. rewrite GroupOptimum.ignored. now apply ok.
Qed.

Print Assumptions first.
Print Assumptions finish_zero.
Print Assumptions phases.
Print Assumptions upper.
Print Assumptions optimal.
