(** Open and close the actual name and level stores around successful
    workers. Persistent level children remain persistent on entry. They
    must still be persistent when a worker relinquishes its scratch tier. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelGraphExtension
  AguaLArenaLevelScratchInvariant AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphBoundary AguaLPendingGraphLevel AguaLPendingGraphReset
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameGraphExtension
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelGraphExtension
  AguaLArenaLevelScratchInvariant AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphBoundary AguaLPendingGraphReset.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphLifecycle.

Lemma framed names levels m t : Frame m t -> NameLevelInvariant names levels m ->
  NameLevelInvariant names levels t.
Proof.
  intros F [N L I]. constructor.
  - apply (name_stores_read_frame names m t); [apply (stores _ _ F)|apply (stores _ _ F)|
      apply (stores _ _ F)|apply (arrays _ _ F);discriminate|apply (arrays _ _ F);discriminate|exact N].
  - apply (level_stores_read_frame levels m t); [exact (stores _ _ F)|
      intro u;apply (arrays _ _ F);intro Same;apply (f_equal arr) in Same;discriminate|intro u;apply (arrays _ _ F);intro Same;apply (f_equal arr) in Same;discriminate|
      intro u;apply (arrays _ _ F);intro Same;apply (f_equal arr) in Same;discriminate|exact L].
  - exact I.
Qed.

Lemma closed names levels m :
  NameLevelInvariant names levels m -> levelScratchOpen levels = false -> nameScratchOpen names = false.
Proof.
  intros [N L _] Off.
  rewrite <- (proj1 (proj1 N)),(proj1 (level_stores_observed levels m L)). exact Off.
Qed.

(** After the word-size test, reason about an arbitrary decoded handle.
    No tier test depends on the reduction of 32-bit conversion. *)
Local Opaque U AguaLArenaHandle.tier decode isWide AguaLArenaHandle.tag AguaLArenaHandle.index.
Lemma names_extend names on : nameScratchOpen names = false ->
  NameViewsExtend names (resetNames names on).
Proof.
  intros Closed h node View. unfold nameView in *.
  rewrite Closed in View. destruct (U h <? hmodulus); [|discriminate].
  cbv zeta in View |- *.
  set (decoded := (@decode NameKind h)) in *. clearbody decoded.
  destruct (isWide decoded); [discriminate|].
  unfold nameRowsAt in *.
  destruct (tier decoded =? 0); [exact View|discriminate].
Qed.

Theorem enabled_state names levels m t :
  NameLevelInvariant names levels m -> levelScratchOpen levels = false ->
  Reset m (W 1) t ->
  NameLevelInvariant (resetNames names true) (enableLevelScratch levels) t /\
  LevelScratchInvariant (enableLevelScratch levels) /\
  NameViewsExtend names (resetNames names true) /\
  LevelViewsExtend levels (enableLevelScratch levels).
Proof.
  intros State Off [Room F].
  pose proof (enable_level_scratch_closed levels Off (invariant_graph _ _ _ State)) as Inv.
  split.
  - apply (framed _ _ _ _ F). constructor.
    + exact (AguaLPendingGraphReset.names names m (W 1) (invariant_names _ _ _ State) Room).
    + exact (AguaLPendingGraphReset.levels levels m (W 1) (invariant_levels _ _ _ State) Room).
    + exact (proj1 Inv).
  - exact (conj Inv (conj (names_extend _ _ (closed _ _ _ State Off))
      (AguaLPendingGraphLevel.views levels Off))).
Qed.

Local Opaque AguaCheckerSourceProgram invoke.
Theorem enter names levels fuel s values t :
  NameLevelInvariant names levels (heap s) -> levelScratchOpen levels = false ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_enter" [] s = Ok (values,t) ->
  NameLevelInvariant (resetNames names true) (enableLevelScratch levels) (heap t) /\
  LevelScratchInvariant (enableLevelScratch levels) /\
  NameViewsExtend names (resetNames names true) /\
  LevelViewsExtend levels (enableLevelScratch levels).
Proof.
  intros H Off Call. exact (enabled_state _ _ _ _ H Off (entry _ _ _ _ Call)).
Qed.

Theorem drop names levels fuel s values t :
  NameLevelInvariant names levels (heap s) -> PersistentLevelChildren levels ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "scratch_drop" [] s = Ok (values,t) ->
  NameLevelInvariant (resetNames names false) (dropLevelScratch levels) (heap t).
Proof.
  intros State Persistent Call.
  destruct (dropped _ _ _ _ Call) as (m & F & Room & Last).
  destruct (framed _ _ _ _ F State) as [Names Levels Graph]. rewrite Last. constructor.
  - exact (AguaLPendingGraphReset.names names m (W 0) Names Room).
  - exact (AguaLPendingGraphReset.levels levels m (W 0) Levels Room).
  - exact (drop_level_graph_invariant _ Graph Persistent).
Qed.

End AguaLPendingGraphLifecycle.
