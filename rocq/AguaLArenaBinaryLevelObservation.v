(** Physical observations of both binary level tables after exact packed
    append/column/growth calls. All unaffected tables and open mode persist. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaColumns AguaLArenaPairFind AguaLArenaColumnAppend AguaLArenaGrowHash
  AguaLArenaColumnPackedRelation AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaPairFind AguaLArenaColumnAppend AguaLArenaGrowHash AguaLArenaColumnPackedRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryLevelObservation.
Definition binaryConstructor (imax:bool) := if imax then CIMax else CMax.
Definition binaryColumn (imax:bool) : nat := if imax then 57%nat else 56%nat.
Definition binaryNode (imax:bool) a b := if imax then NodeIMax a b else NodeMax a b.
Definition binaryRows rows (imax:bool) := if imax then imaxRows rows else maxRows rows.
Definition withBinaryRows rows (imax:bool) tb := if imax then
  LevelTables (zeroRows rows) (succRows rows) (maxRows rows) tb (paramRows rows)
  else LevelTables (zeroRows rows) (succRows rows) tb (imaxRows rows) (paramRows rows).
Definition withBinaryGraph graph imax persistent scratch := LevelGraph
  (withBinaryRows (persistentLevels graph) imax persistent) (withBinaryRows (scratchLevels graph) imax scratch) (levelScratchOpen graph).
Lemma with_binary_rows_same rows imax : withBinaryRows rows imax (binaryRows rows imax)=rows.
Proof. destruct rows,imax; reflexivity. Qed.
Lemma with_binary_graph_persistent graph imax a b dd h :
  withBinaryGraph graph imax (push pairEq (binaryRows (persistentLevels graph) imax) (a,b) dd h)
    (binaryRows (scratchLevels graph) imax)=appendLevelGraph graph false (binaryNode imax a b) dd h.
Proof.
  unfold withBinaryGraph,appendLevelGraph; rewrite with_binary_rows_same; destruct imax; reflexivity.
Qed.
Lemma with_binary_graph_scratch graph imax a b dd h :
  withBinaryGraph graph imax (binaryRows (persistentLevels graph) imax)
    (push pairEq (binaryRows (scratchLevels graph) imax) (a,b) dd h)=
  appendLevelGraph graph true (binaryNode imax a b) dd h.
Proof.
  unfold withBinaryGraph,appendLevelGraph; rewrite with_binary_rows_same; destruct imax; reflexivity.
Qed.
Local Opaque U W.
Theorem binary_frame_level_tier imax rows newRows m mf t u vs j i q :
  ColumnAppendObservation (binaryConstructor imax) (binaryColumn imax) m mf t vs j i q -> U t<2 -> U u<2 ->
  LevelTierObserved rows m u ->
  U (count (constructorSchema (binaryConstructor imax)) mf u)=Z.of_nat (List.length (nodes newRows)) ->
  ColumnRelation (word*word) (handle LevelKind) word (W 0) (binaryColumn imax) (fun d=>d) mf u newRows ->
  LevelTierObserved (withBinaryRows rows imax newRows) mf u.
Proof.
  intros Frame T V Obs Count Column; destruct imax; cbn [binaryConstructor binaryColumn] in Frame,Count,Column.
  - assert (Counts:forall c,c<>CIMax -> count (constructorSchema c) mf u=count (constructorSchema c) m u).
    { intros c Different; eapply column_push_other_count; [exact Frame|discriminate|congruence|exact T|exact V]. }
    constructor; cbn [withBinaryRows zeroRows succRows maxRows imaxRows paramRows].
    + change (readWord mf (tier0 1) (add (W 8) u)) with (count (constructorSchema CZero) mf u).
      rewrite (Counts CZero ltac:(discriminate)); exact (zero_count rows m u Obs).
    + change (readWord mf (tier0 1) (add (W 6) u)) with (count (constructorSchema CSucc) mf u).
      rewrite (Counts CSucc ltac:(discriminate)); exact (succ_count rows m u Obs).
    + change (readWord mf (tier0 1) (add (W 10) u)) with (count (constructorSchema CMax) mf u).
      rewrite (Counts CMax ltac:(discriminate)); exact (max_count rows m u Obs).
    + exact Count.
    + change (readWord mf (tier0 1) (add (W 14) u)) with (count (constructorSchema CParam) mf u).
      rewrite (Counts CParam ltac:(discriminate)); exact (param_count rows m u Obs).
    + eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
      exact (succ_column rows m u Obs).
    + eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
      exact (max_column rows m u Obs).
    + exact Column.
  - assert (Counts:forall c,c<>CMax -> count (constructorSchema c) mf u=count (constructorSchema c) m u).
    { intros c Different; eapply column_push_other_count; [exact Frame|discriminate|congruence|exact T|exact V]. }
    constructor; cbn [withBinaryRows zeroRows succRows maxRows imaxRows paramRows].
    + change (readWord mf (tier0 1) (add (W 8) u)) with (count (constructorSchema CZero) mf u).
      rewrite (Counts CZero ltac:(discriminate)); exact (zero_count rows m u Obs).
    + change (readWord mf (tier0 1) (add (W 6) u)) with (count (constructorSchema CSucc) mf u).
      rewrite (Counts CSucc ltac:(discriminate)); exact (succ_count rows m u Obs).
    + exact Count.
    + change (readWord mf (tier0 1) (add (W 12) u)) with (count (constructorSchema CIMax) mf u).
      rewrite (Counts CIMax ltac:(discriminate)); exact (imax_count rows m u Obs).
    + change (readWord mf (tier0 1) (add (W 14) u)) with (count (constructorSchema CParam) mf u).
      rewrite (Counts CParam ltac:(discriminate)); exact (param_count rows m u Obs).
    + eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
      exact (succ_column rows m u Obs).
    + exact Column.
    + eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
      exact (imax_column rows m u Obs).
Qed.
Theorem binary_frame_level_observed graph imax m mf t vs j i q on persistent scratch :
  ColumnAppendObservation (binaryConstructor imax) (binaryColumn imax) m mf t vs j i q ->
  U t<2 -> LevelObserved graph m ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun d=>d)
    fnvPair mf on persistent scratch ->
  LevelObserved (withBinaryGraph graph imax persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [[_ [_ [PR [SR Layout]]]] [PC SC]].
  split.
  - rewrite (column_push_open_flag (binaryConstructor imax) (binaryColumn imax) m mf t vs j i q
      Frame ltac:(destruct imax; discriminate) T); exact Flag.
  - split.
    + eapply binary_frame_level_tier; [exact Frame|exact T|reflexivity|exact P|exact (proj1 PR)|exact PC].
    + eapply binary_frame_level_tier; [exact Frame|exact T|reflexivity|exact S|exact (proj1 SR)|exact SC].
Qed.
Print Assumptions binary_frame_level_observed.
End AguaLArenaBinaryLevelObservation.
