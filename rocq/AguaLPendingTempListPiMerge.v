(** The five witnesses agree on the physical CTL[1] bit. Assemble
    their two sets of tables into one concrete levelGraph. This also
    lets the actual reset contract handle the generation and scratch
    slot changes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetInvoke AguaLPendingLqReset AguaLPendingGraphReset
  AguaLPendingTempListPiStore AguaLPendingTempListPiTables AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaLevelGraph
  AguaLArenaLevelStores AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetInvoke AguaLPendingTempListPiStore AguaLPendingTempListPiTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiMerge.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U invoke exec set64.
Definition mode m := negb (X64Words.eqb (readWord m (tier0 1) (W 1)) (W 0)).
Theorem graph m : Live m -> exists graph, LevelStores graph m.
Proof.
  intro All.
  destruct (All Zero) as (z & zp & zs & Z0).
  destruct (All Succ) as (u & up & us & U0).
  destruct (All Max) as (a & ap & as0 & M0).
  destruct (All IMax) as (b & bp & bs & I0).
  destruct (All Param) as (p & pp & ps & P0).
  assert (FZ : mode m = z) by exact (proj1 (proj2 Z0)).
  assert (FU : mode m = u) by exact (proj1 (proj2 (proj1 U0))).
  assert (FM : mode m = a) by exact (proj1 (proj2 (proj1 M0))).
  assert (FI : mode m = b) by exact (proj1 (proj2 (proj1 I0))).
  assert (FP : mode m = p) by exact (proj1 (proj2 P0)).
  subst z u a b p.
  exists (LevelGraph (LevelTables zp up ap bp pp) (LevelTables zs us as0 bs ps) (mode m)).
  exact (conj Z0 (conj U0 (conj M0 (conj I0 P0)))).
Qed.
Theorem reset k f s vs t :
  invoke P (exec P k) "scratch_reset" [f] s = Ok (vs,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Run Start. destruct (graph _ Start) as [g Stores].
  destruct (scratch_reset_success _ _ _ _ _ _ AguaLPendingLqReset.reset_code Run)
    as [_ [End Bound]]. subst t.
  exact (AguaLPendingTempListPiStore.stores _ _
    (AguaLPendingGraphReset.levels _ _ f Stores Bound)).
Qed.
End AguaLPendingTempListPiMerge.
Print Assumptions AguaLPendingTempListPiMerge.graph AguaLPendingTempListPiMerge.reset.
