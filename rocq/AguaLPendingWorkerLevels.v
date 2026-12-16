(** The worker may allocate scratch nodes with arbitrary children.
    We use only the five complete physical table relations at its
    return. None of those children survive the next scratch reset. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelScratchInvariant AguaLArenaReadFrameStores
  AguaLArenaScratchResetMemory AguaLPendingGraphBoundary AguaLPendingGraphReset
  AguaLPendingLevelZero AguaLPendingLevelSucc AguaLPendingLevelMax
  AguaLPendingLevelIMax AguaLPendingLevelParam AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaLevelGraph AguaLArenaLevelStores
  AguaLArenaLevelScratchInvariant AguaLArenaReadFrameStores.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerLevels.
Module B := AguaLPendingGraphBoundary.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem worker p q k v g s vs t :
  LevelStores (LevelGraph p q true) (heap s) ->
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) ->
  exists fresh, LevelStores (LevelGraph p fresh true) (heap t).
Proof.
  intros [Z [S [M [I A]]]] Run.
  destruct (AguaLPendingLevelZero.worker (zeroRows p) k v g s vs t Run (zeroRows q) Z) as [z Z'].
  destruct (AguaLPendingLevelSucc.worker (succRows p) k v g s vs t Run (succRows q) S) as [u S'].
  destruct (AguaLPendingLevelMax.worker (maxRows p) k v g s vs t Run (maxRows q) M) as [m M'].
  destruct (AguaLPendingLevelIMax.worker (imaxRows p) k v g s vs t Run (imaxRows q) I) as [i I'].
  destruct (AguaLPendingLevelParam.worker (paramRows p) k v g s vs t Run (paramRows q) A) as [a A'].
  exists (LevelTables z u m i a). exact (conj Z' (conj S' (conj M' (conj I' A')))).
Qed.
Theorem drop graph q m u :
  LevelStores (LevelGraph (persistentLevels graph) q true) m ->
  B.Frame m u -> bound (W 62) (words u (tier0 1)) = true ->
  LevelStores (dropLevelScratch graph) (AguaLArenaScratchResetMemory.scratchResetMemory u (W 0)).
Proof.
  intros Store Frame Room.
  refine (AguaLPendingGraphReset.levels (LevelGraph (persistentLevels graph) q true) u (W 0) _ Room).
  eapply level_stores_read_frame; [exact (B.stores _ _ Frame)| | | |exact Store].
  all: intro tier; apply (B.arrays _ _ Frame); intro Same; apply (f_equal arr) in Same; discriminate.
Qed.
End AguaLPendingWorkerLevels.
Print Assumptions AguaLPendingWorkerLevels.worker AguaLPendingWorkerLevels.drop.
