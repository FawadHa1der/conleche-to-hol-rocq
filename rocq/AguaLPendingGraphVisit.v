(** Lift the concrete lifecycle through the actual traversal prefix. Only
    earlier worker bodies remain as a hypothesis. Neither reset, the phase B
    handoff nor the worker at the requested index is assumed to preserve
    graph observations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelScratchInvariant
  AguaLArenaNameLevelInvariant AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprBvarExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLPendingGraphLifecycle AguaLPendingGraphState AguaLPendingRange
  AguaLPendingPhaseB AguaLPendingItem AguaLPendingVisits AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelScratchInvariant
  AguaLArenaNameLevelInvariant AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprBvarExtension AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLPendingGraphState AguaLPendingRange AguaLPendingPhaseB AguaLPendingItem AguaLPendingVisits.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphVisit.

(** After the word-size test, reason about an arbitrary decoded handle.
    No tier test depends on the reduction of 32-bit conversion. *)
Local Opaque U AguaLArenaHandle.tier decode isWide AguaLArenaHandle.tag AguaLArenaHandle.index.
Lemma retain x y m :
  Observed x m -> Closed x -> Grows x y -> Grows x (cleared y false).
Proof.
  intros [State [Lists Expr]] Off [Names [Levels [Us Es]]].
  pose proof (AguaLPendingGraphLifecycle.closed _ _ _ State Off) as NamesOff.
  pose proof (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ State))) as Flag.
  unfold Closed in Off. rewrite Off in Flag.
  assert (ListsOff : universeListsOpen (ul x) = false) by (rewrite <- (proj1 Lists);exact Flag).
  assert (ExprOff : exprScratchOpen (eg x) = false) by (rewrite <- (proj1 Expr);exact Flag).
  split.
  - intros h a At. pose proof (Names _ _ At) as Fresh.
    unfold nameView,nameRowsAt in At,Fresh |- *. rewrite NamesOff in At.
    destruct (U h <? hmodulus); [|discriminate].
    cbv zeta in At,Fresh |- *.
    set (decoded := (@decode NameKind h)) in *. clearbody decoded.
    destruct (isWide decoded); [discriminate|].
    destruct (tier decoded =? 0); [exact Fresh|discriminate].
  - split.
    + intros h a d At.
      change (levelView (resetLevelScratch (lg y) false) h = Some (a,d)).
      rewrite level_view_reset,(level_view_closed_persistent _ _ _ _ Off At).
      exact (Levels _ _ _ At).
    + split.
      * intros h a At. pose proof (Us _ _ At) as Fresh.
        unfold universeListView,universeListRowsAt in At,Fresh |- *. rewrite ListsOff in At.
        destruct (U h <? hmodulus); [|discriminate].
        cbv zeta in At,Fresh |- *.
        set (decoded := (@decode LevelsKind h)) in *. clearbody decoded.
        destruct (tier decoded =? 0); [exact Fresh|discriminate].
      * intros h a At. pose proof (Es _ _ At) as Fresh.
        unfold exprView,exprRowsAt in At,Fresh |- *. rewrite ExprOff in At.
        destruct (U h <? hmodulus); [|discriminate].
        cbv zeta in At,Fresh |- *.
        set (decoded := (@decode ExprKind h)) in *. clearbody decoded.
        destruct (tier decoded =? 0); [exact Fresh|discriminate].
Qed.

Open Scope nat_scope.
Local Opaque AguaCheckerSourceProgram exec invoke pendingState U W mul add.

(** The prior worker may append to any tier. The only old handles needed
    are those already visible before its own scratch_enter. *)
Definition Bodies tag lo hi initial :=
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
    exists y, Observed y (heap t) /\ PersistentLevelChildren (lg y) /\ Grows x y.

Lemma prefix tag lo hi initial final :
  Ordered tag lo hi initial final -> Bodies tag lo hi initial ->
  forall x, Observed x initial -> Closed x -> Grown x final.
Proof.
  intro Order. induction Order as [index m|
    index limit initial fuel start returned middle final Before Small Heap Item Tail IH].
  - intros _ x H Off. exists x. exact (conj H (conj Off (refl x))).
  - intros Rules x H Off.
    destruct (item_exact _ _ _ _ _ _ Item) as
      (_ & _ & k & _ & _ & evs & entered & g & v & cvs & t & dvs & dropped &
       Enter & Group & Vis & Check & Drop & Last).
    rewrite <- Heap in H.
    destruct (AguaLPendingGraphState.enter x k
      (State (heap start) (localsInit [W (Z.of_nat index);tag])) evs entered H Off Enter) as [At [Inv _]].
    assert (Here : Ordered tag index index initial (heap start)) by (rewrite Heap;constructor).
    destruct (Rules index start k evs entered v g cvs t ltac:(lia) Here
        Enter Group Vis Check x H Off At Inv) as (y & Out & Children & Grow).
    assert (After : Observed (cleared y false) (heap middle)).
    { rewrite Last. exact (AguaLPendingGraphState.drop y k
        (setLocs t [4] cvs) dvs dropped Out Children Drop). }
    assert (Later : Bodies tag (Datatypes.S index) limit (heap middle)).
    { intros j u l vs en a b ws w Inside Pre.
      exact (Rules j u l vs en a b ws w ltac:(lia)
        (AguaLPendingRange.next tag index j initial fuel start returned middle
          (heap u) ltac:(lia) Small Heap Item Pre)). }
    destruct (IH Later (cleared y false) After eq_refl) as (z & ZObs & ZOff & More).
    exists z. exact (conj ZObs (conj ZOff (trans _ _ _ (retain _ _ _ H Off Grow) More))).
Qed.

Definition Previous m count j :=
  forall tag, ld64 m (tier0 240) (W 3) = Ok tag ->
    Bodies tag 0 j (heap (pendingState m count)).

Theorem visit x m count last j pc v g k s t :
  Observed x m -> Closed x -> Previous m count j ->
  Visit m count last j pc v g k s t ->
  exists y, Observed y (heap s) /\ Grows x y /\ LevelScratchInvariant (lg y).
Proof.
  intros Start Off Rules (tag & start & middle & evs & entered & dvs & dropped &
    Header & Prefix & _ & Enter & _ & _ & Place & _).
  destruct (prefix _ _ _ _ _ Prefix (Rules _ Header) x (pending _ _ count Start) Off)
    as (a & Before & ClosedA & Grow).
  destruct (AguaLPendingGraphState.enter a (Datatypes.S k)
    (State (heap start) (localsInit [W (Z.of_nat j);tag])) evs entered Before ClosedA Enter)
    as (After & Invariant & Step).
  subst s. exists (cleared a true). exact (conj After (conj (trans _ _ _ Grow Step) Invariant)).
Qed.

Theorem first x m count last pc v g k s t :
  Observed x m -> Closed x -> Visit m count last 0 pc v g k s t ->
  exists y, Observed y (heap s) /\ Grows x y /\ LevelScratchInvariant (lg y).
Proof.
  intros H Off Event. eapply visit; [exact H|exact Off| |exact Event].
  intros tag _ i start fuel evs entered a b cvs out Inside. lia.
Qed.

(** Share the intermediate graph witnesses explicitly. Transitivity does
    not presume uniqueness of a heap's finite table representation. *)
Theorem from_base x base m count last j pc v g k s t :
  Observed x base -> Grown x m -> Previous m count j ->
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
  exact (conj N (conj N' (conj UL (conj UL' (conj E (conj E' (trans _ _ _ Grow More))))))).
Qed.
End AguaLPendingGraphVisit.
