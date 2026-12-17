(** A guarded physical successor payload is narrow in every observed
    worker graph. The canonical parent handle is reconstructed from
    count bounds. Graph closure then gives the child's actual view. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelGraphClosed AguaLArenaLevelGraphView
  AguaLArenaNameLevelInvariant AguaLFrontIdGet AguaLPendingGraphState
  AguaLPendingTempHandles AguaLPendingTempReads.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
  AguaLArenaHandleWords AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaRelation AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalNodes AguaLArenaLevelGraphClosed AguaLArenaLevelGraphView
  AguaLArenaNameLevelInvariant AguaLFrontIdGet AguaLPendingGraphState.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempSuccessors.
Module R := AguaLPendingTempReads.
Lemma zero : U (W 0) = 0.
Proof. reflexivity. Qed.
Lemma one : U (W 1) = 1.
Proof. reflexivity. Qed.
Lemma scalar m u i :
  field (constructorSchema CSucc) m u i (W 0) = readWord m (tierA 6 u) i.
Proof.
  change (readWord m (tierA 6 u) (add (mul i (W 1)) (W 0)) = readWord m (tierA 6 u) i).
  rewrite add_zero. unfold mul. rewrite one,Z.mul_1_r,W_U. reflexivity.
Qed.
Local Opaque U W add ld64 levelView.
Lemma capacity g m u :
  LevelStores g m -> U u < 2 -> U (count (constructorSchema CSucc) m u) <= 67108864.
Proof.
  intros [_ [[[_ [_ [A [B _]]]] _] _]] Small.
  destruct (tier_word_cases _ Small) as [Eq|Eq];subst u.
  - rewrite (proj1 A). exact (proj1 (proj2 A)).
  - rewrite (proj1 B). exact (proj1 (proj2 B)).
Qed.
Lemma active g m u : LevelNodesObserved g m ->
  u = W 0 \/ readWord m (tier0 1) (W 1) <> W 0 ->
  ((U u =? 0) || levelScratchOpen g) = true.
Proof.
  intros [Open _] [Eq|Enabled].
  - subst u. rewrite zero. reflexivity.
  - rewrite <- Open,(proj2 (X64Words.eqb_false _ _) Enabled). apply orb_true_r.
Qed.
Theorem successors g m : LevelStores g m -> LevelGraphClosed g -> R.Succ m.
Proof.
  intros Stores Closed u i x Small Open Count Load.
  change (U i < U (count (constructorSchema CSucc) m u)) in Count.
  assert (Narrow : U i < 67108864) by exact (Z.lt_le_trans _ _ _ Count (capacity _ _ _ Stores Small)).
  pose proof (level_stores_nodes_observed _ _ Stores) as Obs.
  pose proof (physical_level_node_readback _ _ _ 1 i
    (level_nodes_observed_tier _ _ _ Obs Small)) as Payload.
  change ((if U i <? U (count (constructorSchema CSucc) m u)
    then Some (NodeSucc (field (constructorSchema CSucc) m u i (W 0))) else None)
    = option_map fst (levelNodeAt (levelRowsAt g (U u)) 1 (Z.to_nat (U i)))) in Payload.
  rewrite (proj2 (Z.ltb_lt _ _) Count),scalar,(front_id_ld64 _ _ _ _ Load) in Payload.
  assert (Tag : U (W 1) < 16) by (rewrite one;lia).
  pose proof (level_view_narrow g (W 1) u i Tag Small Narrow (active _ _ _ Obs Open)) as View.
  rewrite one in View. rewrite <- View in Payload.
  destruct (levelView g (narrowWord (W 1) u i)) as [[node d]|] eqn:Parent;[|discriminate].
  change (Some (NodeSucc x) = Some node) in Payload. injection Payload as Eq. subst node.
  destruct (Closed _ _ _ Parent) as (child & data & Seen).
  exact (level_view_fit _ _ _ _ Seen).
Qed.
Corollary observed graph m : Observed graph m -> R.Succ m.
Proof.
  intros [[Names Stores [_ [Closed _]]] _]. exact (successors _ _ Stores Closed).
Qed.
End AguaLPendingTempSuccessors.
Print Assumptions AguaLPendingTempSuccessors.observed.
