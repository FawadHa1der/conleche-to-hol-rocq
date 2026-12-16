(** The four graph observations at pending worker boundaries. No allocated
    scratch handles survive a reset in this model. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelScratchInvariant
  AguaLArenaNameLevelInvariant AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprReadFrame AguaLArenaExprBvarExtension AguaLArenaPool AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLPendingGraphBoundary AguaLPendingGraphReset AguaLPendingGraphSyntax
  AguaLPendingGraphLifecycle AguaLPendingPhaseB AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
  AguaLArenaNameGraph AguaLArenaNameGraphExtension AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaLevelGraphExtension AguaLArenaLevelScratchInvariant
  AguaLArenaNameLevelInvariant AguaLArenaExprGraph AguaLArenaExprObservation
  AguaLArenaExprReadFrame AguaLArenaExprBvarExtension AguaLArenaPool AguaLArenaPoolReadback
  AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLPendingGraphBoundary AguaLPendingGraphReset AguaLPendingGraphSyntax
  AguaLPendingPhaseB.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphState.

Record graphs := Graphs {
  ng : nameGraph; lg : levelGraph; ul : universeListGraph; eg : exprGraph
}.
Definition Observed x m :=
  NameLevelInvariant (ng x) (lg x) m /\
  UniverseListsObserved (ul x) m /\ ExprObserved (eg x) m.
Definition Grows x y :=
  NameViewsExtend (ng x) (ng y) /\ LevelViewsExtend (lg x) (lg y) /\
  UniverseListViewsExtend (ul x) (ul y) /\ ExprViewsExtend (eg x) (eg y).
Definition cleared x on := Graphs (resetNames (ng x) on) (resetLevelScratch (lg x) on)
  (resetLists (ul x) on) (resetExpr (eg x) on).
Definition Closed x := levelScratchOpen (lg x) = false.
Definition Grown x m :=
  exists y, Observed y m /\ Closed y /\ Grows x y.
Lemma refl x : Grows x x.
Proof. split; [|split; [|split]]; intros; assumption. Qed.
Lemma trans x y z : Grows x y -> Grows y z -> Grows x z.
Proof.
  intros [A [B [C D]]] [E [F [G H]]]. split.
  - intros h a At. exact (E _ _ (A _ _ At)).
  - split.
    + intros h a d At. exact (F _ _ _ (B _ _ _ At)).
    + split.
      * intros h us At. exact (G _ _ (C _ _ At)).
      * intros h a At. exact (H _ _ (D _ _ At)).
Qed.

Definition Reads m t :=
  (forall c, StoreReadFrame (constructorSchema c) m t) /\
  (forall u, words t (tierA 0 u) = words m (tierA 0 u)) /\
  (forall u, words t (tierA 55 u) = words m (tierA 55 u)) /\
  (forall u, words t (tierA 56 u) = words m (tierA 56 u)) /\
  (forall u, words t (tierA 57 u) = words m (tierA 57 u)).

Lemma lists_read m t graph : Reads m t -> UniverseListsObserved graph m ->
  UniverseListsObserved graph t.
Proof.
  intros [Frames [Pool _]] [Flag [P S]].
  assert (Words : forall n base i, poolWordsFrom n t base i = poolWordsFrom n m base i).
  { induction n as [|n IH]; intros base i; [reflexivity|].
    cbn [poolWordsFrom]. rewrite IH. unfold poolRead,readWord. rewrite Pool. reflexivity. }
  assert (Tier : forall rows u, U u < 2 -> UniverseListTierObserved rows m u ->
    UniverseListTierObserved rows t u).
  { intros rows u Small [Count Fields]. constructor.
    - rewrite (read_frame_count _ _ _ (Frames CLevels) u Small). exact Count.
    - intros i key At. unfold universeListRecord,poolWords.
      rewrite !(read_framed_field _ m t u i _ (Frames CLevels)),Words. exact (Fields i key At). }
  split.
  - rewrite (read_frame_open _ _ _ (Frames CLevels)). exact Flag.
  - exact (conj (Tier _ (W 0) eq_refl P) (Tier _ (W 1) eq_refl S)).
Qed.

Lemma read x m t : Reads m t -> Observed x m -> Observed x t.
Proof.
  intros Frame [[N L I] [Lists Expr]]. pose proof Frame as [Frames [Pool [A [B C]]]]. split.
  - constructor.
    + exact (name_stores_read_frame _ _ _ (Frames CAnon) (Frames CStr) (Frames CNum)
        (Pool (W 0)) (Pool (W 1)) N).
    + exact (level_stores_read_frame _ _ _ Frames A B C L).
    + exact I.
  - split; [exact (lists_read _ _ _ Frame Lists)|].
    apply (expr_observed_read_frame _ m t); [exact Frames| |exact Expr].
    intro address. unfold poolRead,readWord. now rewrite Pool.
Qed.

Lemma framed x m t : Frame m t -> Observed x m -> Observed x t.
Proof.
  intro F. apply (read x m t). split; [exact (stores _ _ F)|].
  split; [|split; [|split]]; intro u; apply (arrays _ _ F);
    intro Same; apply (f_equal arr) in Same; discriminate.
Qed.

Lemma pending x m count : Observed x m -> Observed x (heap (pendingState m count)).
Proof.
  apply (read x m (heap (pendingState m count))). unfold pendingState. destruct (X64Words.eqb (globals m 10) (W 0)).
  all: split; [intro c;constructor;try reflexivity;try (intros;reflexivity);
    intro u;destruct c;split;reflexivity|split; [|split; [|split]];intro u;reflexivity].
Qed.

Local Opaque AguaCheckerSourceProgram invoke.
Theorem enter x fuel s vs t :
  Observed x (heap s) -> Closed x ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_enter" [] s = Ok (vs,t) ->
  Observed (cleared x true) (heap t) /\ LevelScratchInvariant (lg (cleared x true)) /\
  Grows x (cleared x true).
Proof.
  intros [State [Lists Expr]] Off Run.
  destruct (AguaLPendingGraphBoundary.entry _ _ _ _ Run) as [Room F].
  destruct (AguaLPendingGraphLifecycle.enter _ _ _ _ _ _ State Off Run)
    as (NL & Inv & NameViews & LevelViews).
  assert (Old : negb (X64Words.eqb (readWord (heap s) (tier0 1) (W 1)) (W 0)) = false).
  { rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ State))). exact Off. }
  split.
  - apply (framed (cleared x true) _ _ F). split.
    + constructor.
      * exact (AguaLPendingGraphReset.names _ _ (W 1) (invariant_names _ _ _ State) Room).
      * exact (AguaLPendingGraphReset.levels _ _ (W 1) (invariant_levels _ _ _ State) Room).
      * exact (proj1 Inv).
    + exact (conj (AguaLPendingGraphSyntax.lists _ _ (W 1) Lists Room)
        (AguaLPendingGraphSyntax.expressions _ _ (W 1) Expr Room)).
  - split; [exact Inv|]. split; [exact NameViews|]. split; [exact LevelViews|]. split.
    + exact (lists_extend _ true (eq_trans (eq_sym (proj1 Lists)) Old)).
    + exact (expr_extend _ true (eq_trans (eq_sym (proj1 Expr)) Old)).
Qed.

Theorem drop x fuel s vs t :
  Observed x (heap s) -> PersistentLevelChildren (lg x) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_drop" [] s = Ok (vs,t) ->
  Observed (cleared x false) (heap t).
Proof.
  intros H Children Run. destruct (dropped _ _ _ _ Run) as (m & F & Room & Last).
  destruct (framed _ _ _ F H) as [NL [Lists Expr]]. split.
  - exact (AguaLPendingGraphLifecycle.drop _ _ _ _ _ _ (proj1 H) Children Run).
  - rewrite Last. exact (conj (AguaLPendingGraphSyntax.lists _ _ (W 0) Lists Room)
      (AguaLPendingGraphSyntax.expressions _ _ (W 0) Expr Room)).
Qed.
End AguaLPendingGraphState.
Print Assumptions AguaLPendingGraphState.pending AguaLPendingGraphState.enter
  AguaLPendingGraphState.drop.
