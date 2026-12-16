(** Assemble the four existing Observed components for a prior worker.
    Return-time level stores and the level graph invariant remain open.
    The other three components follow from the call itself, old slices,
    and the earlier physical observations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelScratchInvariant
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLPendingGraphBoundary AguaLPendingGraphState AguaLPendingGraphVisit
  AguaLPendingRange AguaLPendingPhaseB AguaLPendingPersistentCode
  AguaLPendingPersistentFrame AguaLPendingPersistentLevel AguaLPendingPersistentSyntax
  AguaLPendingPersistentVisit AguaLPendingWorkerNames AguaLPendingReadTables
  AguaLPendingLiteralTags AguaLPendingScratchPool AguaLPendingPoolLists
  AguaLPendingPoolSites AguaLPendingPoolHistory AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelScratchInvariant
  AguaLArenaLevelMetadataPreservation AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingGraphVisit AguaLPendingRange AguaLPendingPhaseB
  AguaLPendingPersistentFrame AguaLPendingPersistentLevel AguaLPendingPersistentSyntax
  AguaLPendingReadTables AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingWorkerReturn.
Local Notation P := AguaCheckerSourceProgram.
Definition Levels t := exists g, LevelStores g t /\ LevelGraphInvariant g.
Lemma low m t : Frame m t -> Legal m (W 0) -> Legal t (W 0).
Proof.
  intros F Good i Live. rewrite (count_eq m t CLit F) in Live.
  rewrite (field_eq m t CLit i (W 0) F). exact (Good i Live).
Qed.
Local Opaque AguaCheckerSourceProgram invoke exec.
Theorem observed x k v g s vs t :
  Observed (cleared x true) (heap s) -> AguaLPendingPersistentCode.opened (heap s) ->
  invoke P (exec P k) "check_value_group" [v;g] s = Ok (vs,t) ->
  Slices (heap s) (heap t) CStr 1 2 -> Levels (heap t) ->
  exists y, Observed y (heap t).
Proof.
  intros [N [_ [_ [EL EH]]]] Flag Run Bytes [graph [Stores Inv]].
  pose proof (AguaLPendingPersistentFrame.worker _ _ _ _ _ _ Flag Run) as FrameAt.
  pose proof (AguaLPendingWorkerNames.worker (ng x) _ _ _ _ _ _ FrameAt Bytes
    (invariant_names _ _ _ N) Run) as Names.
  pose proof (low _ _ FrameAt (observed_legal _ _ _ EL)) as P0.
  pose proof (AguaLPendingLiteralTags.worker _ _ _ _ _ _ Run (observed_legal _ _ _ EH)) as P1.
  exists (Graphs (ng (cleared x true)) graph (listGraph (heap t)) (expressionGraph (heap t))).
  split; [constructor; [exact Names|exact Stores|exact Inv]|].
  exact (conj (list_observation _) (expression_observation _ P0 P1)).
Qed.
Open Scope nat_scope.
Definition LevelCalls m n j :=
  forall tag, ld64 m (tier0 240) (W 3) = Ok tag ->
  forall i start k evs entered v g cvs t,
    0 <= i < j ->
    Ordered tag 0 i (heap (pendingState m n)) (heap start) ->
    invoke P (exec P k) "scratch_enter" []
      (State (heap start) (localsInit [W (Z.of_nat i);tag])) = Ok (evs,entered) ->
    ld64 (heap entered) (tier0 137) (mul (W 3) (W (Z.of_nat i))) = Ok g ->
    ld64 (heap entered) (tier0 137) (add (mul (W 3) (W (Z.of_nat i))) (W 2)) = Ok v ->
    invoke P (exec P k) "check_value_group" [v;g]
      (setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v) = Ok (cvs,t) ->
    forall x, Observed x (heap start) -> Closed x ->
    Observed (cleared x true) (heap entered) ->
    LevelScratchInvariant (lg (cleared x true)) -> Levels (heap t).
Theorem previous m n j :
  Ready m -> AguaLPendingPoolSites.Arithmetic -> LevelCalls m n j -> Previous m n j.
Proof.
  intros R Math Calls. apply AguaLPendingPersistentVisit.previous.
  intros tag Header i start k evs entered v g cvs t Inside Prefix Enter Group Vis Check x Obs Off At Inv.
  pose proof (AguaLPendingPoolHistory.ordered _ _ _ _ _ Prefix
    (AguaLPendingPoolHistory.pending _ n R)) as Before.
  pose proof (AguaLPendingPoolHistory.enter _ _ _ _ Enter Before) as Inputs.
  pose proof (AguaLPendingPoolSites.worker _ _ _ _ _ _ Math Check) as Keep.
  pose proof (slices _ _ Inputs (high _ _ _ _ Enter) Keep) as Pool.
  pose proof (Calls tag Header i start k evs entered v g cvs t Inside Prefix
    Enter Group Vis Check x Obs Off At Inv) as More.
  split; [exact Pool|]. exact (observed x k v g
    (setLoc (setLoc (setLocs entered [4] evs) 2 g) 3 v) cvs t At
    (proj1 (AguaLPendingGraphBoundary.enter _ _ _ _ Enter)) Check (proj1 Pool) More).
Qed.
End AguaLPendingWorkerReturn.
Print Assumptions AguaLPendingWorkerReturn.observed AguaLPendingWorkerReturn.previous.
