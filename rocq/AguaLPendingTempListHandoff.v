(** Across earlier visits, a persistent CLevels slice survives both
    scratch resets and the exact successful worker call.  Entry has
    no live scratch rows.  The initial pin width follows independently
    from the loaded frontend's physical zero result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLIwReset AguaLIwResetGraph
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaHandle AguaLArenaLevelPhysicalNodes AguaLArenaStoreReadFrame
  AguaLArenaScratchResetMemory AguaLArenaScratchResetNameFrame AguaLArenaUniverseListPhysical
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath
  AguaLPendingNameHeaders AguaLPendingParamFlow AguaLPendingMemoSortRows
  AguaLPendingLocalCalls AguaLPendingLevelMemo AguaLPendingLqEntry AguaLPendingPhysicalZero
  AguaLPendingPersistentSyntax AguaLPendingPersistentFrame AguaLPendingGraphBoundary
  AguaLPendingRange AguaLPendingPhaseB AguaLPendingItem AguaLPendingHighVisit
  AguaLPendingScratchPool AguaLPendingPoolHistory AguaLPendingPoolArithmetic
  AguaLPendingSliceClosed AguaLPendingDriver AguaLPendingTempHandles
  AguaLPendingTempRuleRows AguaLPendingTempListFresh AguaLPendingTempListRead
  AguaLPendingTempListEntry AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLIwReset AguaLArenaMemory AguaLArenaSchemas
  AguaLArenaSchemaArrays AguaLArenaStoreReadFrame AguaLArenaScratchResetMemory
  AguaLArenaScratchResetNameFrame AguaLArenaUniverseListPhysical
  AguaLPendingPhaseB AguaLPendingItem AguaLPendingScratchPool
  AguaLPendingDecode AguaLPendingValueCalls AguaLPendingVisits AguaLPendingWorkerOrder
  AguaLPendingGraphState AguaLPendingMissEffects AguaLPendingExprRows AguaLPendingLqPath.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListHandoff.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke.

Definition Persistent m := forall i,
  U i < U (AguaLArenaSchema.count (constructorSchema CLevels) m (W 0)) ->
  Forall AguaLPendingTempHandles.Low (universeListRecord m (W 0) i).

Lemma carry m t :
  AguaLPendingPoolHistory.Preserved m t ->
  AguaLPendingPersistentSyntax.Slices m t CLevels 0 1 ->
  Persistent m -> Persistent t.
Proof.
  intros [Counts Fields] Pool Before i Live.
  rewrite Counts in Live. unfold universeListRecord. rewrite !Fields.
  rewrite (Pool i Live). exact (Before i Live).
Qed.

Lemma unchanged m t : AguaLPendingPoolHistory.Preserved m t ->
  (forall u, words t (tierA 0 u) = words m (tierA 0 u)) ->
  Persistent m -> Persistent t.
Proof.
  intros Frame Arrays. apply (carry _ _ Frame).
  intros i Live. exact (AguaLPendingTempListFresh.words_same _ _ _ _ Arrays).
Qed.

Lemma reset m f : Persistent m -> Persistent (scratchResetMemory m f).
Proof.
  exact (unchanged _ _ (AguaLPendingPoolHistory.reset m f) (scratch_reset_pool_array m f)).
Qed.

Lemma framed m t : AguaLPendingGraphBoundary.Frame m t -> Persistent m -> Persistent t.
Proof.
  intro Frame. apply (unchanged _ _ (AguaLPendingPoolHistory.framed _ _ Frame)).
  intro u. apply (AguaLPendingGraphBoundary.arrays _ _ Frame). discriminate.
Qed.

Lemma enter k s vs t :
  invoke P (exec P k) "scratch_enter" [] s = Ok (vs,t) ->
  Persistent (heap s) -> Persistent (heap t).
Proof.
  intros Run Table. destruct (AguaLPendingGraphBoundary.entry _ _ _ _ Run) as [_ Frame].
  exact (framed _ _ Frame (reset _ _ Table)).
Qed.

Lemma drop k s vs t :
  invoke P (exec P k) "scratch_drop" [] s = Ok (vs,t) ->
  Persistent (heap s) -> Persistent (heap t).
Proof.
  intros Run Table.
  destruct (AguaLPendingGraphBoundary.dropped _ _ _ _ Run) as (mid & Frame & _ & Last).
  rewrite Last. exact (reset _ _ (framed _ _ Frame Table)).
Qed.

Lemma ordered tag lo hi initial final :
  AguaLPendingRange.Ordered tag lo hi initial final ->
  Ready initial -> Persistent initial -> Persistent final.
Proof.
  intro Order. induction Order as [i m|
    i limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - trivial.
  - intros Room Table. rewrite <- Heap in Room,Table.
    destruct (item_exact _ _ _ _ _ _ Item) as
      (_ & _ & k & _ & _ & evs & entered & g & v & cvs & t & dvs & dropped &
        Enter & _ & _ & Check & Drop & Last).
    pose proof (proj1 (AguaLPendingGraphBoundary.enter _ _ _ _ Enter)) as Flag.
    pose proof (AguaLPendingPoolHistory.enter _ _ _ _ Enter Room) as Inputs.
    apply IH; rewrite Last.
    + exact (AguaLPendingPoolHistory.drop _ _ _ _ Drop
        (AguaLPendingPoolHistory.check _ _ _ _ _ _ Check Flag Inputs)).
    + pose proof (AguaLPendingPoolArithmetic.worker _ _ _ _ _ _ Check) as Kept.
      pose proof (AguaLPendingScratchPool.slices _ _ Inputs
        (AguaLPendingScratchPool.high _ _ _ _ Enter) Kept) as Pool.
      pose proof (AguaLPendingPersistentFrame.worker k v g
        (setLoc (setLoc (setLocs entered [4%nat] evs) 2 g) 3 v) cvs t Flag Check) as Frame.
      exact (drop _ _ _ _ Drop (carry _ _
        (AguaLPendingPoolHistory.active _ _ Frame) (proj1 (proj2 Pool))
        (enter _ _ _ _ Enter Table))).
Qed.

Lemma pending m n : Persistent m -> Persistent (heap (pendingState m n)).
Proof.
  apply (unchanged m).
  - unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); split.
    all: intro c; destruct c; intros; reflexivity.
  - unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)); intro u; reflexivity.
Qed.

Lemma iw m : Persistent m -> Persistent (iwResetMemory m).
Proof.
  apply (unchanged m).
  - split.
    + intro c. exact (read_frame_count _ _ _
        (AguaLIwResetGraph.constructor_reads c m) (W 0) eq_refl).
    + intros c i j. exact (read_framed_field _ _ _ _ _ _
        (AguaLIwResetGraph.constructor_reads c m)).
  - intro u. apply AguaLIwResetGraph.arrays. discriminate.
Qed.

Theorem visit m count last j pc v g k s t :
  Ready m -> Persistent m -> Visit m count last j pc v g k s t ->
  AguaLPendingTempListRead.Lists (iwResetMemory (heap s)).
Proof.
  intros Room Table (tag & start & middle & evs & entered & dvs & dropped &
    _ & Prefix & _ & Enter & _ & _ & Place & _).
  pose proof (ordered _ _ _ _ _ Prefix
    (AguaLPendingPoolHistory.pending _ _ Room) (pending _ _ Table)) as Prior.
  pose proof (enter _ _ _ _ Enter Prior) as Now. rewrite Place.
  change (AguaLPendingTempListRead.Lists (iwResetMemory (heap entered))).
  intros u i Small Open Live. destruct (tier_small_cases _ Small) as [->| ->].
  - exact (iw _ Now _ Live).
  - rewrite (AguaLPendingHighVisit.empty _ _ _ _ Enter CLevels) in Live.
    change (U i < 0) in Live. pose proof (U_range i). lia.
Qed.

Lemma pin input pins m count last j pc v g k s t :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Visit m count last j pc v g k s t ->
  AguaLPendingTempHandles.Low (AguaLPendingLevelMemo.pinned (iwResetMemory (heap s))).
Proof.
  intros Small Hand Event.
  destruct (AguaLPendingPhysicalZero.prepared _ _ _ _ Small Hand)
    as (user & levels & base & Prepared & Zero).
  rewrite (AguaLPendingLqEntry.pin_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prepared Event).
  unfold AguaLArenaLevelPhysicalNodes.physicalLevelView in Zero.
  destruct (U (AguaLPendingLevelMemo.pinned base) <? AguaLArenaHandle.hmodulus) eqn:Fit.
  - exact (proj1 (Z.ltb_lt _ _) Fit).
  - discriminate.
Qed.

Theorem both input pins m count last j pc v g k s t f base graph :
  Z.of_nat (List.length input) < halfModulus ->
  AguaLPendingDriver.Handoff input pins m count ->
  Persistent m -> Visit m count last j pc v g k s t ->
  Ordered k v g (vg pc) (heap s) (heap t) f ->
  Observed graph (iwResetMemory (heap s)) -> Tables (iwResetMemory (heap s)) ->
  Sorts (iwResetMemory (heap s)) ->
  AguaLPendingNameHeaders.Headers (iwResetMemory (heap s)) ->
  AguaLPendingParamFlow.Table (iwResetMemory (heap s)) ->
  AguaLPendingMemoSortRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingTempRuleRows.Table (iwResetMemory (heap s)) ->
  AguaLPendingLocalCalls.Effects "infer" (inner f) [W 0;v;W 0;type_word (vg pc)] (iwResetMemory (heap s)) base /\
  AguaLPendingLocalCalls.Effects "whnf" (depth f) [W 0;v;W 0;head_word (types f)] (inferred f) base.
Proof.
  intros Small Hand Width Event Flow Seen Good Rows Headers Table Cache Rules.
  pose proof (AguaLPendingSliceClosed.ready _ _ _ _ Hand) as Start.
  exact (AguaLPendingTempListEntry.both m count last j pc v g k s t f base graph
    Start Event Flow Seen Good Rows Headers Table Cache Rules
    (visit _ _ _ _ _ _ _ _ _ _ Start Width Event)
    (pin _ _ _ _ _ _ _ _ _ _ _ _ Small Hand Event)).
Qed.
End AguaLPendingTempListHandoff.
Print Assumptions AguaLPendingTempListHandoff.visit
  AguaLPendingTempListHandoff.pin
  AguaLPendingTempListHandoff.both.
