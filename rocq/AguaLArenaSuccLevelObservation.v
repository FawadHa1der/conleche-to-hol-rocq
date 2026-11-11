(** Updating the actual successor store preserves the physical observations
    of all other level tables. The new successor counters/columns come from
    the already-proved complete source-call store postcondition. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaTable AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaGrowHash
  AguaLArenaColumnWordRelation AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaGrowHash AguaLArenaColumnWordRelation
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccLevelObservation.
Definition withSuccRows rows tb := LevelTables (zeroRows rows) tb (maxRows rows) (imaxRows rows) (paramRows rows).
Definition withSuccGraph graph persistent scratch := LevelGraph
  (withSuccRows (persistentLevels graph) persistent) (withSuccRows (scratchLevels graph) scratch) (levelScratchOpen graph).
Lemma with_succ_rows_same rows : withSuccRows rows (succRows rows)=rows.
Proof. destruct rows; reflexivity. Qed.
Lemma with_succ_graph_persistent graph key dd h :
  withSuccGraph graph (push eqb (succRows (persistentLevels graph)) key dd h) (succRows (scratchLevels graph))=
  appendLevelGraph graph false (NodeSucc key) dd h.
Proof.
  unfold withSuccGraph,appendLevelGraph; rewrite with_succ_rows_same; reflexivity.
Qed.
Lemma with_succ_graph_scratch graph key dd h :
  withSuccGraph graph (succRows (persistentLevels graph)) (push eqb (succRows (scratchLevels graph)) key dd h)=
  appendLevelGraph graph true (NodeSucc key) dd h.
Proof.
  unfold withSuccGraph,appendLevelGraph; rewrite with_succ_rows_same; reflexivity.
Qed.
Local Opaque U W.
Theorem succ_frame_level_tier rows newSucc m mf t u vs j i q :
  ColumnAppendObservation CSucc 55 m mf t vs j i q -> U t<2 -> U u<2 ->
  LevelTierObserved rows m u ->
  U (count (constructorSchema CSucc) mf u)=Z.of_nat (List.length (nodes newSucc)) ->
  ColumnRelation word (handle LevelKind) word (W 0) 55 (fun d=>d) mf u newSucc ->
  LevelTierObserved (withSuccRows rows newSucc) mf u.
Proof.
  intros Frame T V Obs Count Column.
  assert (Counts:forall c,c<>CSucc -> count (constructorSchema c) mf u=count (constructorSchema c) m u).
  { intros c Different; eapply column_push_other_count; [exact Frame|discriminate|congruence|exact T|exact V]. }
  constructor; cbn [withSuccRows zeroRows succRows maxRows imaxRows paramRows].
  - change (readWord mf (tier0 1) (add (W 8) u)) with (count (constructorSchema CZero) mf u).
    rewrite (Counts CZero ltac:(discriminate)); exact (zero_count rows m u Obs).
  - exact Count.
  - change (readWord mf (tier0 1) (add (W 10) u)) with (count (constructorSchema CMax) mf u).
    rewrite (Counts CMax ltac:(discriminate)); exact (max_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 12) u)) with (count (constructorSchema CIMax) mf u).
    rewrite (Counts CIMax ltac:(discriminate)); exact (imax_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 14) u)) with (count (constructorSchema CParam) mf u).
    rewrite (Counts CParam ltac:(discriminate)); exact (param_count rows m u Obs).
  - exact Column.
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (max_column rows m u Obs).
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (imax_column rows m u Obs).
Qed.
Theorem succ_frame_level_observed graph m mf t vs j i q on persistent scratch :
  ColumnAppendObservation CSucc 55 m mf t vs j i q -> U t<2 -> LevelObserved graph m ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun d=>d) fnvWord mf on persistent scratch ->
  LevelObserved (withSuccGraph graph persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [[_ [_ [PR [SR Layout]]]] [PC SC]].
  split.
  - rewrite (column_push_open_flag CSucc 55 m mf t vs j i q Frame ltac:(discriminate) T); exact Flag.
  - split.
    + eapply succ_frame_level_tier; [exact Frame|exact T|reflexivity|exact P|exact (proj1 PR)|exact PC].
    + eapply succ_frame_level_tier; [exact Frame|exact T|reflexivity|exact S|exact (proj1 SR)|exact SC].
Qed.
Print Assumptions succ_frame_level_observed.
End AguaLArenaSuccLevelObservation.
