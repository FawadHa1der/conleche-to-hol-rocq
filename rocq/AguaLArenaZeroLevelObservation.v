(** Updating the zero table preserves all other level observations. The
    footprint is exact appendRecord; column zero is only a frame exclusion,
    not an added source write or a machine primitive. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaNullaryAppend AguaLArenaLevelGraph
  AguaLArenaLevelPhysical AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaNullaryAppend AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroLevelObservation.
Definition withZeroRows rows tb := LevelTables tb (succRows rows) (maxRows rows) (imaxRows rows) (paramRows rows).
Definition withZeroGraph graph persistent scratch := LevelGraph
  (withZeroRows (persistentLevels graph) persistent) (withZeroRows (scratchLevels graph) scratch) (levelScratchOpen graph).
Lemma with_zero_rows_same rows : withZeroRows rows (zeroRows rows)=rows.
Proof. destruct rows; reflexivity. Qed.
Lemma with_zero_graph_persistent graph dd h :
  withZeroGraph graph (push (fun _ _=>true) (zeroRows (persistentLevels graph)) tt dd h) (zeroRows (scratchLevels graph))=
  appendLevelGraph graph false NodeZero dd h.
Proof. unfold withZeroGraph,appendLevelGraph; rewrite with_zero_rows_same; reflexivity. Qed.
Lemma with_zero_graph_scratch graph dd h :
  withZeroGraph graph (zeroRows (persistentLevels graph)) (push (fun _ _=>true) (zeroRows (scratchLevels graph)) tt dd h)=
  appendLevelGraph graph true NodeZero dd h.
Proof. unfold withZeroGraph,appendLevelGraph; rewrite with_zero_rows_same; reflexivity. Qed.
Local Opaque U W.
Theorem zero_frame_level_tier rows newZero m mf t u vs j i q :
  ColumnAppendObservation CZero 0 m mf t vs j i q -> U t<2 -> U u<2 ->
  LevelTierObserved rows m u ->
  U (count (constructorSchema CZero) mf u)=Z.of_nat (List.length (nodes newZero)) ->
  LevelTierObserved (withZeroRows rows newZero) mf u.
Proof.
  intros Frame T V Obs Count.
  assert (Counts:forall c,c<>CZero -> count (constructorSchema c) mf u=count (constructorSchema c) m u).
  { intros c Different; eapply column_push_other_count; [exact Frame|discriminate|congruence|exact T|exact V]. }
  constructor; cbn [withZeroRows zeroRows succRows maxRows imaxRows paramRows].
  - exact Count.
  - change (readWord mf (tier0 1) (add (W 6) u)) with (count (constructorSchema CSucc) mf u).
    rewrite (Counts CSucc ltac:(discriminate)); exact (succ_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 10) u)) with (count (constructorSchema CMax) mf u).
    rewrite (Counts CMax ltac:(discriminate)); exact (max_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 12) u)) with (count (constructorSchema CIMax) mf u).
    rewrite (Counts CIMax ltac:(discriminate)); exact (imax_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 14) u)) with (count (constructorSchema CParam) mf u).
    rewrite (Counts CParam ltac:(discriminate)); exact (param_count rows m u Obs).
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (succ_column rows m u Obs).
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (max_column rows m u Obs).
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (imax_column rows m u Obs).
Qed.
Theorem zero_frame_level_observed graph m mf t vs j i q on persistent scratch :
  ColumnAppendObservation CZero 0 m mf t vs j i q -> U t<2 -> LevelObserved graph m ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf on persistent scratch ->
  LevelObserved (withZeroGraph graph persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [_ [_ [PR [SR Layout]]]].
  split.
  - rewrite (column_push_open_flag CZero 0 m mf t vs j i q Frame ltac:(discriminate) T); exact Flag.
  - split.
    + eapply zero_frame_level_tier; [exact Frame|exact T|reflexivity|exact P|exact (proj1 PR)].
    + eapply zero_frame_level_tier; [exact Frame|exact T|reflexivity|exact S|exact (proj1 SR)].
Qed.
Print Assumptions zero_frame_level_observed.
End AguaLArenaZeroLevelObservation.
