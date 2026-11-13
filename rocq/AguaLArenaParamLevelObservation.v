(** Updating the parameter table preserves all other level observations. The
    footprint is exact appendRecord; column zero is only a frame exclusion,
    not an added source write or a machine primitive. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaTable AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaLevelGraph
  AguaLArenaLevelPhysical AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
  AguaLArenaColumns AguaLArenaColumnAppend AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaColumnOtherObservations AguaLArenaLevelGraphAppend.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamLevelObservation.
Definition withParamRows rows tb := LevelTables (zeroRows rows) (succRows rows) (maxRows rows) (imaxRows rows) tb.
Definition withParamGraph graph persistent scratch := LevelGraph
  (withParamRows (persistentLevels graph) persistent) (withParamRows (scratchLevels graph) scratch) (levelScratchOpen graph).
Lemma with_param_rows_same rows : withParamRows rows (paramRows rows)=rows.
Proof. destruct rows; reflexivity. Qed.
Lemma with_param_graph_persistent graph key dd h :
  withParamGraph graph (push eqb (paramRows (persistentLevels graph)) key dd h) (paramRows (scratchLevels graph))=
  appendLevelGraph graph false (NodeParam key) dd h.
Proof. unfold withParamGraph,appendLevelGraph; rewrite with_param_rows_same; reflexivity. Qed.
Lemma with_param_graph_scratch graph key dd h :
  withParamGraph graph (paramRows (persistentLevels graph)) (push eqb (paramRows (scratchLevels graph)) key dd h)=
  appendLevelGraph graph true (NodeParam key) dd h.
Proof. unfold withParamGraph,appendLevelGraph; rewrite with_param_rows_same; reflexivity. Qed.
Local Opaque U W.
Theorem param_frame_level_tier rows newParam m mf t u vs j i q :
  ColumnAppendObservation CParam 0 m mf t vs j i q -> U t<2 -> U u<2 ->
  LevelTierObserved rows m u ->
  U (count (constructorSchema CParam) mf u)=Z.of_nat (List.length (nodes newParam)) ->
  LevelTierObserved (withParamRows rows newParam) mf u.
Proof.
  intros Frame T V Obs Count.
  assert (Counts:forall c,c<>CParam -> count (constructorSchema c) mf u=count (constructorSchema c) m u).
  { intros c Different; eapply column_push_other_count; [exact Frame|discriminate|congruence|exact T|exact V]. }
  constructor; cbn [withParamRows zeroRows succRows maxRows imaxRows paramRows].
  - change (readWord mf (tier0 1) (add (W 8) u)) with (count (constructorSchema CZero) mf u).
    rewrite (Counts CZero ltac:(discriminate)); exact (zero_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 6) u)) with (count (constructorSchema CSucc) mf u).
    rewrite (Counts CSucc ltac:(discriminate)); exact (succ_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 10) u)) with (count (constructorSchema CMax) mf u).
    rewrite (Counts CMax ltac:(discriminate)); exact (max_count rows m u Obs).
  - change (readWord mf (tier0 1) (add (W 12) u)) with (count (constructorSchema CIMax) mf u).
    rewrite (Counts CIMax ltac:(discriminate)); exact (imax_count rows m u Obs).
  - exact Count.
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (succ_column rows m u Obs).
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (max_column rows m u Obs).
  - eapply column_observe; [eapply column_push_other_column; [exact Frame|discriminate|discriminate|discriminate|discriminate]|].
    exact (imax_column rows m u Obs).
Qed.
Theorem param_frame_level_observed graph m mf t vs j i q on persistent scratch :
  ColumnAppendObservation CParam 0 m mf t vs j i q -> U t<2 -> LevelObserved graph m ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord mf on persistent scratch ->
  LevelObserved (withParamGraph graph persistent scratch) mf.
Proof.
  intros Frame T [Flag [P S]] [_ [_ [PR [SR Layout]]]].
  split.
  - rewrite (column_push_open_flag CParam 0 m mf t vs j i q Frame ltac:(discriminate) T); exact Flag.
  - split.
    + eapply param_frame_level_tier; [exact Frame|exact T|reflexivity|exact P|exact (proj1 PR)].
    + eapply param_frame_level_tier; [exact Frame|exact T|reflexivity|exact S|exact (proj1 SR)].
Qed.
Print Assumptions param_frame_level_observed.
End AguaLArenaParamLevelObservation.
