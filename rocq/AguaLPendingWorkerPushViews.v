(** The physical list and expression readers preserve every previous
    success for an append to either tier. The wide application case is
    dispatched separately. No well-formedness of old heap contents is
    assumed in this direction. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
  AguaLArenaExprPhysical AguaLArenaUniverseListPhysical
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingWorkerReadback
  AguaLPendingWorkerPushRows
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaHandleFields
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolReadback
  AguaLArenaExprPhysical AguaLArenaUniverseListPhysical
  AguaLPendingPinPushes AguaLPendingPinWrites AguaLPendingWorkerReadback
  AguaLPendingWorkerPushRows.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPushViews.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram exec invoke W U add tier index AguaLArenaHandle.tag isWide.
Definition Flag m t := readWord t (tier0 1) (W 1) = readWord m (tier0 1) (W 1).
Definition Lists m t := forall u i, U u < 2 -> U i < n CLevels m u ->
  universeListRecord t u i = universeListRecord m u i.
Definition Fields m t := forall c u i, U u < 2 -> U i < n c m u ->
  exprRecordFields c t u i = exprRecordFields c m u i.

Lemma small k (h : handle k) : U (W (tier h)) < 2.
Proof.
  pose proof (handle_tier_bound k h). rewrite U_W,Z.mod_small; unfold wordModulus;lia.
Qed.

Lemma record_ok m t c u i node :
  All m t -> Fields m t -> U u < 2 ->
  physicalExprRecord c m u i = Some node -> physicalExprRecord c t u i = Some node.
Proof.
  intros Before Keep Tier Read. unfold physicalExprRecord in *.
  destruct (U i <? U (count (constructorSchema c) m u)) eqn:Bound; [|discriminate].
  apply Z.ltb_lt in Bound.
  pose proof (proj1 (Before c u Tier)) as Grow. unfold n in Grow.
  rewrite (proj2 (Z.ltb_lt _ _) (Z.lt_le_trans _ _ _ Bound Grow)).
  rewrite (Keep _ _ _ Tier Bound). exact Read.
Qed.
Lemma expr m t : Flag m t -> All m t -> Fields m t -> ExprStable m t.
Proof.
  intros Open Before Keep h node. unfold physicalExprView. rewrite Open.
  destruct (U h <? hmodulus); [|discriminate].
  destruct ((tier (@decode ExprKind h) =? 0) ||
    negb (X64Words.eqb (readWord m (tier0 1) (W 1)) (W 0))); [|discriminate].
  pose proof (small ExprKind (decode h)) as Tier.
  destruct (isWide (@decode ExprKind h)).
  - exact (record_ok _ _ _ _ _ _ Before Keep Tier).
  - unfold physicalExprNarrow.
    repeat match goal with
    | |- context [if ?test then _ else _] => destruct test
    end; first [exact (record_ok _ _ _ _ _ _ Before Keep Tier)|discriminate].
Qed.

Lemma lists m t : Flag m t -> All m t -> Lists m t -> ListStable m t.
Proof.
  intros Open Before Keep h vs. unfold physicalUniverseListView. rewrite Open.
  destruct (U h <? hmodulus); [|discriminate].
  destruct ((tier (@decode LevelsKind h) =? 0) ||
    negb (X64Words.eqb (readWord m (tier0 1) (W 1)) (W 0))); [|discriminate].
  destruct (isWide (@decode LevelsKind h)); [discriminate|].
  destruct (AguaLArenaHandle.tag (@decode LevelsKind h) =? 0); [|discriminate].
  pose proof (small LevelsKind (decode h)) as Tier.
  set (u := W (tier (@decode LevelsKind h))) in *.
  set (i := W (index (@decode LevelsKind h))).
  unfold physicalUniverseListRecord.
  destruct (U i <? U (count (constructorSchema CLevels) m u)) eqn:Bound; [|discriminate].
  apply Z.ltb_lt in Bound.
  pose proof (proj1 (Before CLevels u Tier)) as Grow. unfold n in Grow.
  rewrite (proj2 (Z.ltb_lt _ _) (Z.lt_le_trans _ _ _ Bound Grow)).
  rewrite (Keep _ _ Tier Bound). trivial.
Qed.

Lemma records c m t : Footprint c m t -> All m t -> Fields m t /\ Lists m t.
Proof.
  intros Frame Before.
  pose proof (D.pool_words _ _ _ Frame) as Pool.
  split.
  - intros d u i Tier Live.
    exact (R.read d m t u i Pool (proj2 (Before d u Tier) i Live)).
  - intros u i Tier Live.
    pose proof (proj2 (Before CLevels u Tier) i Live) as Old. unfold R.Old in Old.
    assert (Words : forall len addr j, poolWordsFrom len t addr j = poolWordsFrom len m addr j).
    { induction len as [|len IH]; intros addr j; [reflexivity|].
      cbn [poolWordsFrom]. rewrite IH,Pool. reflexivity. }
    unfold universeListRecord,poolWords.
    repeat rewrite Old by reflexivity. now rewrite Words.
Qed.

Definition Stable m t := (Valid m -> Valid t) /\ ExprStable m t /\ ListStable m t.
Lemma same m : Stable m m.
Proof. exact (conj (fun H => H) (conj (fun _ _ H => H) (fun _ _ H => H))). Qed.
Lemma trans m t u : Stable m t -> Stable t u -> Stable m u.
Proof.
  intros [A [B C]] [D0 [E G]].
  split; [exact (fun Valid => D0 (A Valid))|]. split.
  - intros h node Old. exact (E _ _ (B _ _ Old)).
  - intros h vs Old. exact (G _ _ (C _ _ Old)).
Qed.
Theorem push_views c k u tail s replies t :
  Covered c -> U u < 2 ->
  invoke P (exec P k) (procedure c) (u :: tail) s = Ok (replies,t) ->
  Stable (heap s) (heap t).
Proof.
  intros Family Tier Run.
  pose proof (AguaLPendingPinPushes.frame c k _ _ _ _ Run) as Frame.
  pose proof (AguaLPendingWorkerPushRows.push c k _ _ _ _ _ Family Tier Run) as New.
  pose proof (all_rows _ _ _ _ Frame New) as Before.
  pose proof (F.flag _ _ _ Frame) as Open.
  destruct (records _ _ _ Frame Before) as [Fields Lists].
  exact (conj (tags c _ _ tail Frame New)
    (conj (expr _ _ Open Before Fields) (lists _ _ Open Before Lists))).
Qed.
End AguaLPendingWorkerPushViews.
