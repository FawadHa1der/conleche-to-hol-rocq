(** Fold the concrete check and drop before re-establishing the full
    graph invariant. Scratch syntax is not retained across epochs. We
    require full hash-table relations for the actual scratch level tables
    but no child-presence claim for abandoned scratch nodes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelScratchInvariant AguaLArenaNameLevelInvariant
  AguaLArenaScratchResetMemory AguaLPendingGraphState AguaLPendingGraphReset
  AguaLPendingGraphBoundary AguaLPendingPersistentFrame AguaLPendingPersistentCode
  AguaLPendingPersistentSyntax AguaLPendingWorkerNames AguaLPendingWorkerLevels
  AguaLPendingWorkerSyntax AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaReadFrameStores
  AguaLArenaNameStores AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelScratchInvariant AguaLArenaNameLevelInvariant
  AguaLArenaScratchResetMemory AguaLPendingGraphState AguaLPendingGraphReset
  AguaLPendingPersistentSyntax.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerReset.
Module B := AguaLPendingGraphBoundary.
Local Notation P := AguaCheckerSourceProgram.

Lemma names graph m u :
  NameStores (resetNames graph true) m -> B.Frame m u ->
  bound (W 62) (words u (tier0 1)) = true ->
  NameStores (resetNames graph false) (scratchResetMemory u (W 0)).
Proof.
  intros Store F Room.
  refine (AguaLPendingGraphReset.names (resetNames graph true) u (W 0) _ Room).
  apply (name_stores_read_frame _ m u);
    [apply (B.stores _ _ F)|apply (B.stores _ _ F)|apply (B.stores _ _ F)|
      apply (B.arrays _ _ F);discriminate|apply (B.arrays _ _ F);discriminate|exact Store].
Qed.

Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem reset x k v g s cvs t dvs dropped :
  Observed (cleared x true) (heap s) ->
  LevelScratchInvariant (lg (cleared x true)) ->
  AguaLPendingPersistentCode.opened (heap s) ->
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (cvs,t) ->
  PoolSlices (heap s) (heap t) ->
  invoke P (exec P k) "scratch_drop" [] (setLocs t [4%nat] cvs) = Ok (dvs,dropped) ->
  Observed (cleared x false) (heap dropped).
Proof.
  intros [[N L I] [[_ [Lists _]] [_ [Expr _]]]] [_ Children] Flag Run Pool Drop.
  pose proof (AguaLPendingPersistentFrame.worker _ _ _ _ _ _ Flag Run) as F.
  destruct (AguaLPendingWorkerLevels.worker (persistentLevels (lg x)) emptyLevelTables
    k v g s cvs t L Run) as [q Tables].
  pose proof (AguaLPendingWorkerNames.worker (ng x) k v g s cvs t F (proj1 Pool) N Run) as Names.
  destruct (B.dropped _ _ _ _ Drop) as (u & Flush & Room & Last).
  change (B.Frame (heap t) u) in Flush. rewrite Last.
  split.
  - constructor.
    + exact (names _ _ _ Names Flush Room).
    + exact (AguaLPendingWorkerLevels.drop (lg x) q _ _ Tables Flush Room).
    + exact (drop_level_graph_invariant _ I Children).
  - exact (AguaLPendingWorkerSyntax.drop (ul x) (eg x) _ _ _ F Pool Flush Room Lists Expr).
Qed.
End AguaLPendingWorkerReset.
Print Assumptions AguaLPendingWorkerReset.reset.
