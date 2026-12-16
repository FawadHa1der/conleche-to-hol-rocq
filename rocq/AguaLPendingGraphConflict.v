(** Diagnosis of the closed-only historical interface. This theorem is
    independent of the replacement graph invariant and of any worker rules. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaNameLevelState AguaLArenaLevelScratchInvariant
  AguaLPendingVisits AguaLPendingGraphBoundary.
Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaNameLevelState AguaLArenaLevelScratchInvariant
  AguaLPendingVisits AguaLPendingGraphBoundary.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGraphConflict.

Lemma visit_open m count last j pc v g k s t :
  Visit m count last j pc v g k s t -> readWord (heap s) (tier0 1) (W 1) = W 1.
Proof.
  intros (tag & start & middle & evs & entered & dvs & dropped &
    _ & _ & _ & Enter & _ & _ & Place & _).
  subst s. exact (proj1 (enter _ _ _ _ Enter)).
Qed.

Theorem closed_history_impossible m count last j pc v g k s t names levels :
  Visit m count last j pc v g k s t -> NameLevelState names levels (heap s) -> False.
Proof.
  intros VisitAt [_ Stores Built].
  pose proof (proj1 (level_stores_observed _ _ Stores)) as Flag.
  rewrite (visit_open _ _ _ _ _ _ _ _ _ _ VisitAt),
    (constructed_level_scratch_closed _ Built) in Flag. discriminate.
Qed.
End AguaLPendingGraphConflict.
Print Assumptions AguaLPendingGraphConflict.closed_history_impossible.
