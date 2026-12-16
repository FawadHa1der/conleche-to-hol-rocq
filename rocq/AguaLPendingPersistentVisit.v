(** Reduce GraphVisit.Previous on its actual, ordered calls. The only
    obligations on an earlier worker are the old pool slices and physical
    observations at its return. No preservation of graph views, scratch
    child lifetimes, or intermediate observations is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameMemoryReadback AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelScratchInvariant AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprPhysicalReadback AguaLArenaUniverseListGraph
  AguaLArenaUniverseListReadback AguaLPendingRange AguaLPendingPhaseB
  AguaLPendingGraphBoundary AguaLPendingGraphLifecycle AguaLPendingGraphSyntax
  AguaLPendingGraphState AguaLPendingGraphVisit AguaLPendingPersistentFrame
  AguaLPendingPersistentLevel AguaLPendingPersistentSyntax AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameMemoryReadback AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelScratchInvariant AguaLArenaNameLevelInvariant
  AguaLArenaExprGraph AguaLArenaExprPhysicalReadback AguaLArenaUniverseListGraph
  AguaLArenaUniverseListReadback AguaLPendingRange AguaLPendingPhaseB
  AguaLPendingGraphState AguaLPendingGraphVisit AguaLPendingPersistentFrame
  AguaLPendingPersistentLevel AguaLPendingPersistentSyntax.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPersistentVisit.

Local Opaque U AguaLArenaHandle.decode AguaLArenaHandle.tier AguaLArenaHandle.isWide AguaLArenaHandle.tag AguaLArenaHandle.index.
Theorem retain_body x y start m t :
  Observed x start -> Closed x -> Observed (cleared x true) m ->
  LevelScratchInvariant (lg (cleared x true)) ->
  Frame m t -> PoolSlices m t -> Observed y t ->
  PersistentLevelChildren (lg y) /\ Grows x y.
Proof.
  intros [State [Lists Expr]] Off [Entered [UL E]] [_ Old] F Pool [Out [UL' E']].
  pose proof (invariant_levels _ _ _ Entered) as A.
  pose proof (invariant_levels _ _ _ Out) as B.
  split; [exact (children _ _ _ _ F A B Old)|].
  pose proof (AguaLPendingGraphLifecycle.closed _ _ _ State Off) as NamesOff.
  pose proof (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ State))) as Flag.
  unfold Closed in Off. rewrite Off in Flag.
  assert (ListsOff : universeListsOpen (ul x) = false) by (rewrite <- (proj1 Lists);exact Flag).
  assert (ExprOff : exprScratchOpen (eg x) = false) by (rewrite <- (proj1 Expr);exact Flag).
  split.
  - intros h a At.
    assert (P : persistent (@decode NameKind h) = true).
    { unfold nameView in At. rewrite NamesOff in At. unfold persistent.
      destruct (U h <? hmodulus); [|discriminate].
      cbv zeta in At |- *. set (decoded := (@decode NameKind h)) in *. clearbody decoded.
      destruct (isWide decoded); [discriminate|].
      destruct (tier decoded =? 0); [reflexivity|discriminate]. }
    rewrite <- (name_view_readback _ _ _ (proj1 (invariant_names _ _ _ Out))),
      (name_view m t F Pool h P), (name_view_readback _ _ _ (proj1 (invariant_names _ _ _ Entered))).
    exact (AguaLPendingGraphLifecycle.names_extend _ true NamesOff _ _ At).
  - split.
    + intros h a d At. pose proof (level_view_closed_persistent _ _ _ _ Off At) as P.
      rewrite (AguaLPendingPersistentLevel.views _ _ _ _ _ F A B P).
      change (levelView (resetLevelScratch (lg x) true) h = Some (a,d)).
      now rewrite level_view_reset,P.
    + split.
      * intros h a At.
        assert (P : persistent (@decode LevelsKind h) = true).
        { unfold universeListView in At. rewrite ListsOff in At. unfold persistent.
          destruct (U h <? hmodulus); [|discriminate].
          cbv zeta in At |- *. set (decoded := (@decode LevelsKind h)) in *. clearbody decoded.
          destruct (tier decoded =? 0); [reflexivity|discriminate]. }
        rewrite <- (universe_list_view_readback _ _ _ UL'), (list_view m t F Pool h P),
          (universe_list_view_readback _ _ _ UL).
        exact (AguaLPendingGraphSyntax.lists_extend _ true ListsOff _ _ At).
      * intros h a At.
        assert (P : persistent (@decode ExprKind h) = true).
        { unfold exprView in At. rewrite ExprOff in At. unfold persistent.
          destruct (U h <? hmodulus); [|discriminate].
          cbv zeta in At |- *. set (decoded := (@decode ExprKind h)) in *. clearbody decoded.
          destruct (tier decoded =? 0); [reflexivity|discriminate]. }
        rewrite <- (expr_view_readback _ _ _ E'), (expr_view m t F Pool h P),
          (expr_view_readback _ _ _ E).
        exact (AguaLPendingGraphSyntax.expr_extend _ true ExprOff _ _ At).
Qed.

Open Scope nat_scope.
Local Opaque AguaCheckerSourceProgram exec invoke pendingState U W mul add.

Definition Effects tag lo hi initial :=
  forall i start k evs entered v g cvs t,
    lo <= i < hi ->
    Ordered tag lo i initial (heap start) ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "scratch_enter" []
      (State (heap start) (localsInit [W (Z.of_nat i);tag])) = Ok (evs,entered) ->
    ld64 (heap entered) (tier0 137) (mul (W 3) (W (Z.of_nat i))) = Ok g ->
    ld64 (heap entered) (tier0 137) (add (mul (W 3) (W (Z.of_nat i))) (W 2)) = Ok v ->
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) "check_value_group" [v;g]
      (setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v) = Ok (cvs,t) ->
    forall x, Observed x (heap start) -> Closed x ->
    Observed (cleared x true) (heap entered) ->
    LevelScratchInvariant (lg (cleared x true)) ->
    PoolSlices (heap entered) (heap t) /\ exists y, Observed y (heap t).

Theorem bodies tag lo hi initial : Effects tag lo hi initial -> Bodies tag lo hi initial.
Proof.
  intros EffectsAt i start k evs entered v g cvs t Inside Pre Enter Group Vis Check x H Off At Inv.
  destruct (EffectsAt i start k evs entered v g cvs t Inside Pre Enter Group Vis Check x H Off At Inv)
    as [Pool [y Out]].
  pose proof (proj1 (AguaLPendingGraphBoundary.enter _ _ _ _ Enter)) as Flag.
  pose proof (worker k v g (setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v) cvs t Flag Check) as F.
  exists y. exact (conj Out (retain_body _ _ _ _ _ H Off At Inv F Pool Out)).
Qed.

Definition Earlier m count j :=
  forall tag, ld64 m (tier0 240) (W 3) = Ok tag ->
    Effects tag 0 j (heap (pendingState m count)).
Theorem previous m count j : Earlier m count j -> Previous m count j.
Proof. intros Steps tag H. exact (bodies _ _ _ _ (Steps _ H)). Qed.

End AguaLPendingPersistentVisit.
