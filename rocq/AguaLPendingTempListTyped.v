(** A typed LsStore projection is sufficient for the physical width
    obligation. Only the persistent table is needed for a handoff.
    No correctness or existence of a typed projection is assumed by
    the untyped worker proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
  AguaLArenaTypedLsStore AguaLArenaTypedStoreProjection
  AguaLArenaUniverseListColumnStore AguaLArenaUniverseListGraph
  AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback
  AguaLPendingTempHandles AguaLPendingTempListRead AguaLPendingTempListHandoff.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
  AguaLArenaTypedLsStore AguaLArenaTypedStoreProjection
  AguaLArenaUniverseListColumnStore AguaLArenaUniverseListGraph
  AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListTyped.
Local Opaque W U.

Lemma encoded tb m u i :
  UniverseListTierObserved (lsTableWords tb) m u ->
  U i < U (count (constructorSchema CLevels) m u) ->
  exists key, nth_error (nodes tb) (Z.to_nat (U i)) = Some key /\
              universeListRecord m u i = lsWords key.
Proof.
  intros Rows Live.
  pose proof (universe_list_row_readback _ _ _ i Rows) as Row.
  unfold physicalUniverseListRecord in Row. apply Z.ltb_lt in Live.
  rewrite Live,ls_table_words_node in Row.
  destruct (nth_error (nodes tb) (Z.to_nat (U i))) as [key|]; [|discriminate].
  exists key. split; [reflexivity|]. injection Row as Eq. exact Eq.
Qed.

Theorem persistent tb m :
  UniverseListTierObserved (lsTableWords tb) m (W 0) ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intros Rows i Live. destruct (encoded _ _ _ _ Rows Live) as (key & _ & Eq).
  rewrite Eq. exact (encoded_words_fit key).
Qed.

Theorem columns st m :
  UniverseListColumns m (lsScratchOn st) (lsTableWords (lsPers st)) (lsTableWords (lsScr st)) ->
  AguaLPendingTempListHandoff.Persistent m.
Proof.
  intro Rel. exact (persistent (lsPers st) m (proj1 (proj2 (ls_store_columns_observed _ _ Rel)))).
Qed.

Theorem observed st m :
  UniverseListsObserved (lsStoreGraph st) m ->
  AguaLPendingTempListRead.Lists m.
Proof.
  intros Obs u i Tier Open Live.
  pose proof (observed_universe_list_tier _ _ _ Obs Tier) as Rows.
  unfold universeListRowsAt in Rows.
  destruct (U u =? 0); cbn [lsStoreGraph persistentUniverseLists scratchUniverseLists] in Rows;
    destruct (encoded _ _ _ _ Rows Live) as (key & _ & Eq);
    rewrite Eq; exact (encoded_words_fit key).
Qed.
End AguaLPendingTempListTyped.
Print Assumptions AguaLPendingTempListTyped.persistent.
Print Assumptions AguaLPendingTempListTyped.columns.
Print Assumptions AguaLPendingTempListTyped.observed.
