(** At a successful visit, the preceding concrete workers can be folded
    through their complete scratch_enter, check_value_group, scratch_drop
    sequence. Only the next entry needs a fully observed open graph.
    No earlier worker's return graph, scratch-child closure, body effect
    or per-call arithmetic law is a premise.

    For [visit] the input heap must have a closed [Observed] graph.
    For [from_base] the corresponding requirement is an observation at
    base and a [Grown] witness at the start of phase B. For a nonempty
    prefix this proof also needs [Ready] at phase B: the high pool has
    fewer than 2^40 words, and each live persistent name-string, level-list
    and literal slice ends at or below 2^40. It needs no bound on the
    initial active cursor. At j=0 [first_or_ready] removes even [Ready].
    The concrete [Visit] supplies the successful
    prefix and the next scratch entry. No totality claim follows. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelGraphExtension AguaLArenaLevelScratchInvariant
  AguaLArenaNameLevelInvariant AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprBvarExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLPendingGraphBoundary AguaLPendingGraphState AguaLPendingGraphVisit
  AguaLPendingRange AguaLPendingPhaseB AguaLPendingItem AguaLPendingVisits
  AguaLPendingScratchPool AguaLPendingPoolHistory AguaLPendingPoolArithmetic
  AguaLPendingWorkerReset AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelGraphExtension AguaLArenaLevelScratchInvariant
  AguaLArenaNameLevelInvariant AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprBvarExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLPendingGraphState AguaLPendingRange AguaLPendingPhaseB AguaLPendingItem AguaLPendingVisits.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerPrefix.
Module R := AguaLPendingScratchPool.
Module H := AguaLPendingPoolHistory.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke.

Lemma item x k index tag initial final :
  Observed x initial -> Closed x -> R.Ready initial ->
  ItemAt k index tag initial final ->
  Observed (cleared x false) final /\ R.Ready final.
Proof.
  intros Obs Off Ready (_ & evs & entered & g & v & cvs & t & dvs & dropped &
    Enter & _ & _ & Check & Drop & Last).
  destruct (AguaLPendingGraphState.enter x k (State initial (localsInit [index;tag]))
    evs entered Obs Off Enter) as [At [Inv _]].
  pose proof (proj1 (AguaLPendingGraphBoundary.enter _ _ _ _ Enter)) as Flag.
  pose proof (H.enter _ _ _ _ Enter Ready) as Inputs.
  pose proof (AguaLPendingPoolArithmetic.worker _ _ _ _ _ _ Check) as Kept.
  pose proof (R.slices _ _ Inputs (R.high _ _ _ _ Enter) Kept) as Pool.
  rewrite Last. split.
  - exact (AguaLPendingWorkerReset.reset x k v g
      (setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v) cvs t dvs dropped
      At Inv Flag Check Pool Drop).
  - exact (H.drop _ _ _ _ Drop (H.check _ _ _ _ _ _ Check Flag Inputs)).
Qed.

Theorem prefix tag lo hi initial final :
  Ordered tag lo hi initial final ->
  forall x, Observed x initial -> Closed x -> R.Ready initial -> Grown x final.
Proof.
  intro Order. induction Order as [i m|
    i limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - intros x Obs Off _. exists x. exact (conj Obs (conj Off (AguaLPendingGraphState.refl _))).
  - intros x Obs Off Ready. rewrite <- Heap in Obs,Ready.
    destruct (item_exact _ _ _ _ _ _ Item) as (_ & _ & k & _ & Trace).
    destruct (item _ _ _ _ _ _ Obs Off Ready Trace) as [After More].
    destruct (IH (cleared x false) After eq_refl More) as (y & Y & ClosedY & Grow).
    exists y. split; [exact Y|]. split; [exact ClosedY|].
    exact (AguaLPendingGraphState.trans _ _ _
      (AguaLPendingGraphVisit.retain x x _ Obs Off (AguaLPendingGraphState.refl x)) Grow).
Qed.

Theorem visit x m count last j pc v g k s t :
  Observed x m -> Closed x -> R.Ready m ->
  Visit m count last j pc v g k s t ->
  exists y, Observed y (heap s) /\ Grows x y /\ LevelScratchInvariant (lg y).
Proof.
  intros Start Off Ready (tag & start & middle & evs & entered & dvs & dropped &
    Header & Prefix & _ & Enter & _ & _ & Place & _).
  destruct (prefix _ _ _ _ _ Prefix x (AguaLPendingGraphState.pending _ _ count Start)
    Off (H.pending _ _ Ready)) as (a & Before & ClosedA & Grow).
  destruct (AguaLPendingGraphState.enter a (Datatypes.S k)
    (State (heap start) (localsInit [W (Z.of_nat j);tag])) evs entered Before ClosedA Enter)
    as (After & Invariant & Step).
  subst s. exists (cleared a true).
  exact (conj After (conj (AguaLPendingGraphState.trans _ _ _ Grow Step) Invariant)).
Qed.
Theorem first_or_ready x m count last j pc v g k s t :
  Observed x m -> Closed x -> (j = 0 \/ R.Ready m) ->
  Visit m count last j pc v g k s t ->
  exists y, Observed y (heap s) /\ Grows x y /\ LevelScratchInvariant (lg y).
Proof.
  intros Obs Off [First | Ready] V.
  - subst j. exact (AguaLPendingGraphVisit.first _ _ _ _ _ _ _ _ _ _ Obs Off V).
  - exact (visit _ _ _ _ _ _ _ _ _ _ _ Obs Off Ready V).
Qed.
Theorem from_base x base m count last j pc v g k s t :
  Observed x base -> Grown x m -> R.Ready m ->
  Visit m count last j pc v g k s t ->
  exists later names names' lists lists' graph graph',
    NameLevelInvariant names (lg x) base /\ NameLevelInvariant names' later (heap s) /\
    UniverseListsObserved lists base /\ UniverseListsObserved lists' (heap s) /\
    ExprObserved graph base /\ ExprObserved graph' (heap s) /\
    NameViewsExtend names names' /\ LevelViewsExtend (lg x) later /\
    UniverseListViewsExtend lists lists' /\ ExprViewsExtend graph graph'.
Proof.
  intros [N [UL E]] (a & H & Off & Grow) Prior Event.
  destruct (visit _ _ _ _ _ _ _ _ _ _ _ H Off Prior Event)
    as (y & [N' [UL' E']] & More & _).
  exists (lg y),(ng x),(ng y),(ul x),(ul y),(eg x),(eg y).
  exact (conj N (conj N' (conj UL (conj UL' (conj E (conj E' (AguaLPendingGraphState.trans _ _ _ Grow More))))))).
Qed.
End AguaLPendingWorkerPrefix.
Print Assumptions AguaLPendingWorkerPrefix.prefix AguaLPendingWorkerPrefix.visit
  AguaLPendingWorkerPrefix.first_or_ready AguaLPendingWorkerPrefix.from_base.
