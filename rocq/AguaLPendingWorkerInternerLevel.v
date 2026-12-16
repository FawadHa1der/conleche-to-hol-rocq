(** Both tiers are handled by the actual intern outcome. A successful
    insertion changes one complete table. The remaining four tables
    follow from the checked footprint of the full call. The graph may
    have scratch enabled, so no empty-graph history is assumed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaReadFrameStores
  AguaLArenaExtraConstructorFrame AguaLArenaGrowHash AguaLArenaNullaryAppend
  AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnCode AguaLArenaNullaryInternInvoke
  AguaLArenaWordInternInvoke AguaLArenaLevelInternInvoke AguaLArenaPairLevelInternInvoke
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinTargets
  AguaLPendingWorkerInternerFrame
  AguaCheckerSourceProgram AguaLPendingPinFootprint
  AguaLPendingLevelZero AguaLPendingLevelSucc AguaLPendingLevelMax
  AguaLPendingLevelIMax AguaLPendingLevelParam.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaReadFrameStores
  AguaLArenaExtraConstructorFrame AguaLArenaGrowHash AguaLArenaNullaryAppend
  AguaLArenaWordAppend AguaLArenaColumnWordRelation AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnCode AguaLArenaNullaryInternInvoke
  AguaLArenaWordInternInvoke AguaLArenaLevelInternInvoke AguaLArenaPairLevelInternInvoke
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension
  AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinPushes AguaLPendingPinTargets
  AguaLPendingWorkerInternerFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerInternerLevel.
Local Notation P := AguaCheckerSourceProgram.

Local Opaque AguaCheckerSourceProgram W U add exec invoke.

Definition which n := match n with
  | NodeZero => CZero | NodeSucc _ => CSucc | NodeMax _ _ => CMax
  | NodeIMax _ _ => CIMax | NodeParam _ => CParam
end.
Definition Own c g m :=
  let p := persistentLevels g in
  let q := scratchLevels g in
  let on := levelScratchOpen g in
  let sch := constructorSchema c in
  match c with
  | CZero => NullaryStore unit word LevelKind sch m on (zeroRows p) (zeroRows q)
  | CSucc => WordColumnStore word LevelKind sch 55 (W 0) (fun x => x) fnvWord
      m on (succRows p) (succRows q)
  | CMax => PackedColumnStore word LevelKind sch 56 (W 0) (fun x => x) fnvPair
      m on (maxRows p) (maxRows q)
  | CIMax => PackedColumnStore word LevelKind sch 57 (W 0) (fun x => x) fnvPair
      m on (imaxRows p) (imaxRows q)
  | CParam => WordStore word LevelKind sch fnvWord m on (paramRows p) (paramRows q)
  | _ => True
  end.
Definition after g m scratch n h :=
  appendLevelGraph g scratch n (physicalNodeMetadata arenaTagTable m n) h.
Definition fresh c m (b : bool) :=
  let u := if b then W 1 else W 0 in
  let index := match c with CZero => W 0 | _ => count (constructorSchema c) m u end in
  @decode LevelKind (makeHandle (constructorSchema c) u index).

Lemma other_table d g m t n :
  Footprint (which n) m t -> LevelStores g m -> which n <> d -> Own d g t.
Proof.
  intros F [Z [S [M [K A]]]] Diff.
  pose proof (AguaLPendingPinFootprint.other _ _ _ _ F Diff) as R.
  destruct d; cbn [Own]; try exact I.
  - exact (read_framed_nullary_store _ _ _ _ _ _ _ _ _ R Z).
  - refine (read_framed_word_column _ _ _ _ _ _ _ _ _ _ _ _ R _ S).
    intro u. apply (extra_arrays _ _ _ _ F);
      destruct n; first [discriminate|exfalso; apply Diff; reflexivity].
  - refine (read_framed_packed_column _ _ _ _ _ _ _ _ _ _ _ _ R _ M).
    intro u. apply (extra_arrays _ _ _ _ F);
      destruct n; first [discriminate|exfalso; apply Diff; reflexivity].
  - refine (read_framed_packed_column _ _ _ _ _ _ _ _ _ _ _ _ R _ K).
    intro u. apply (extra_arrays _ _ _ _ F);
      destruct n; first [discriminate|exfalso; apply Diff; reflexivity].
  - exact (read_framed_word_store _ _ _ _ _ _ _ _ _ R A).
Qed.

Lemma other_graph d g m t b n h :
  which n <> d -> Own d g t -> Own d (after g m b n h) t.
Proof.
  intros Diff Keep. destruct d; try exact I.
  all: destruct n; destruct b; first [exact Keep|exfalso;apply Diff;reflexivity].
Qed.

Lemma append c y m t b n :
  which n = c -> Footprint c m t -> Observed y m -> NodeChildrenPresent (lg y) n ->
  Own c (after (lg y) m b n (fresh c m b)) t -> Target c y t.
Proof.
  intros Same F [[_ L G] _] Child Result. subst c.
  assert (Kind : constructorKind (which n) = LevelKind) by (destruct n; reflexivity).
  unfold Target. rewrite Kind.
  set (next := after (lg y) m b n (fresh (which n) m b)) in *.
  assert (All : forall d, Own d next t).
  { intro d. destruct (AguaLPendingPinFootprint.cases (which n) d) as [Equal|Diff].
    - rewrite <- Equal. exact Result.
    - exact (other_graph d (lg y) m t b n (fresh (which n) m b) Diff (other_table d (lg y) m t n F L Diff)). }
  exists next. split.
  - exact (conj (All CZero) (conj (All CSucc) (conj (All CMax) (conj (All CIMax) (All CParam))))).
  - split.
    + exact (physical_append_level_invariant _ _ b n (fresh (which n) m b) G (level_stores_observed _ _ L) Child).
    + apply level_graph_views_extend. apply append_level_graph_extend. exact (proj1 G).
Qed.

Lemma hit c y m : constructorKind c = LevelKind -> Observed y m -> Target c y m.
Proof.
  intros Kind [[_ L G] _]. unfold Target. rewrite Kind.
  exists (lg y). exact (conj L (conj G (fun _ _ _ View => View))).
Qed.

Lemma zero y k s vs t :
  invoke P (exec P k) "intern_zero" [] s = Ok (vs,t) ->
  Observed y (heap s) -> Target CZero y (heap t).
Proof.
  intros Run Seen.
  pose proof (AguaLPendingWorkerInternerFrame.frame CZero k _ _ _ _ eq_refl Run) as F.
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as L.
  destruct (nullary_intern_invoke unit word LevelKind (constructorSchema CZero) tt
    P k "intern_zero" "zero_find" "zero_push" _
    s (levelScratchOpen (lg y))
    (zeroRows (persistentLevels (lg y))) (zeroRows (scratchLevels (lg y)))
    vs t (W 0) ltac:(intros []; reflexivity)
    (constructor_schema_wf CZero) eq_refl
    (proj1 L) AguaLPendingLevelZero.find_code AguaLPendingLevelZero.push_code
    AguaLPendingLevelZero.intern_code Run) as (_ & value & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exact (hit CZero y _ eq_refl Seen).
  - rewrite Same. exact (hit CZero y _ eq_refl Seen).
  - exact (append CZero y _ _ false NodeZero eq_refl F Seen I New).
  - exact (append CZero y _ _ true NodeZero eq_refl F Seen I New).
Qed.

Lemma succ y k s vs t a :
  invoke P (exec P k) "intern_succ" [a] s = Ok (vs,t) ->
  Observed y (heap s) -> NodeChildrenPresent (lg y) (NodeSucc a) ->
  Target CSucc y (heap t).
Proof.
  intros Run Seen Children.
  pose proof (AguaLPendingWorkerInternerFrame.frame CSucc k _ _ _ _ eq_refl Run) as F.
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as L.
  destruct (level_intern_invoke LevelKind (constructorSchema CSucc) 55 arenaTagTable
    P k "intern_succ" "succ_find" "succ_push" (W 67108864) (W 2214592512)
    s a vs t (levelScratchOpen (lg y))
    (succRows (persistentLevels (lg y))) (succRows (scratchLevels (lg y)))
    (levelHasParam arenaTagTable (heap s) a)
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    (proj1 (proj2 L)) eq_refl AguaLPendingLevelSucc.find_code AguaLPendingLevelSucc.push_code
    AguaLPendingLevelSucc.intern_code Run) as (value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exact (hit CSucc y _ eq_refl Seen).
  - rewrite Same. exact (hit CSucc y _ eq_refl Seen).
  - exact (append CSucc y _ _ false (NodeSucc a) eq_refl F Seen Children New).
  - exact (append CSucc y _ _ true (NodeSucc a) eq_refl F Seen Children New).
Qed.

Lemma max y k s vs t a b :
  invoke P (exec P k) "intern_max" [a;b] s = Ok (vs,t) ->
  Observed y (heap s) -> NodeChildrenPresent (lg y) (NodeMax a b) ->
  Target CMax y (heap t).
Proof.
  intros Run Seen Children.
  pose proof (AguaLPendingWorkerInternerFrame.frame CMax k _ _ _ _ eq_refl Run) as F.
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as L.
  destruct (pair_level_intern_invoke LevelKind (constructorSchema CMax) 56 arenaTagTable
    P k "intern_max" "max_find" "max_push" (W 134217728) (W 2281701376)
    s a b vs t (levelScratchOpen (lg y))
    (maxRows (persistentLevels (lg y))) (maxRows (scratchLevels (lg y)))
    (pairHasParam arenaTagTable (heap s) a b)
    (constructor_schema_wf CMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    (proj1 (proj2 (proj2 L))) eq_refl AguaLPendingLevelMax.find_code AguaLPendingLevelMax.push_code
    AguaLPendingLevelMax.intern_code Run) as (_ & _ & value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exact (hit CMax y _ eq_refl Seen).
  - rewrite Same. exact (hit CMax y _ eq_refl Seen).
  - exact (append CMax y _ _ false (NodeMax a b) eq_refl F Seen Children New).
  - exact (append CMax y _ _ true (NodeMax a b) eq_refl F Seen Children New).
Qed.

Lemma imax y k s vs t a b :
  invoke P (exec P k) "intern_imax" [a;b] s = Ok (vs,t) ->
  Observed y (heap s) -> NodeChildrenPresent (lg y) (NodeIMax a b) ->
  Target CIMax y (heap t).
Proof.
  intros Run Seen Children.
  pose proof (AguaLPendingWorkerInternerFrame.frame CIMax k _ _ _ _ eq_refl Run) as F.
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as L.
  destruct (pair_level_intern_invoke LevelKind (constructorSchema CIMax) 57 arenaTagTable
    P k "intern_imax" "imax_find" "imax_push" (W 201326592) (W 2348810240)
    s a b vs t (levelScratchOpen (lg y))
    (imaxRows (persistentLevels (lg y))) (imaxRows (scratchLevels (lg y)))
    (pairHasParam arenaTagTable (heap s) a b)
    (constructor_schema_wf CIMax) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    (proj1 (proj2 (proj2 (proj2 L)))) eq_refl AguaLPendingLevelIMax.find_code AguaLPendingLevelIMax.push_code
    AguaLPendingLevelIMax.intern_code Run) as (_ & _ & value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exact (hit CIMax y _ eq_refl Seen).
  - rewrite Same. exact (hit CIMax y _ eq_refl Seen).
  - exact (append CIMax y _ _ false (NodeIMax a b) eq_refl F Seen Children New).
  - exact (append CIMax y _ _ true (NodeIMax a b) eq_refl F Seen Children New).
Qed.

Lemma param y k s vs t a :
  invoke P (exec P k) "intern_param" [a] s = Ok (vs,t) ->
  Observed y (heap s) -> Target CParam y (heap t).
Proof.
  intros Run Seen.
  pose proof (AguaLPendingWorkerInternerFrame.frame CParam k _ _ _ _ eq_refl Run) as F.
  pose proof (invariant_levels _ _ _ (proj1 Seen)) as L.
  destruct (word_intern_invoke word LevelKind (constructorSchema CParam)
    P k "intern_param" "param_find" "param_push" (W 268435456) (W 2415919104)
    s a vs t (levelScratchOpen (lg y))
    (paramRows (persistentLevels (lg y))) (paramRows (scratchLevels (lg y)))
    (W 1)
    (constructor_schema_wf CParam) eq_refl
    (proj2 (proj2 (proj2 (proj2 L)))) AguaLPendingLevelParam.find_code AguaLPendingLevelParam.push_code
    AguaLPendingLevelParam.intern_code Run) as (value & _ & _ & Out).
  destruct Out as [(i & _ & _ & Same)|[(_ & _ & i & _ & _ & Same)|
    [(_ & _ & _ & New)|(_ & _ & _ & _ & New)]]].
  - rewrite Same. exact (hit CParam y _ eq_refl Seen).
  - rewrite Same. exact (hit CParam y _ eq_refl Seen).
  - exact (append CParam y _ _ false (NodeParam a) eq_refl F Seen I New).
  - exact (append CParam y _ _ true (NodeParam a) eq_refl F Seen I New).
Qed.

End AguaLPendingWorkerInternerLevel.
Print Assumptions AguaLPendingWorkerInternerLevel.zero
  AguaLPendingWorkerInternerLevel.succ AguaLPendingWorkerInternerLevel.max
  AguaLPendingWorkerInternerLevel.imax AguaLPendingWorkerInternerLevel.param.
