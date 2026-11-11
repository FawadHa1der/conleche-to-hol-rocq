(** The complete sort push leaves every level counter and metadata column
    unchanged. Its optional real rehash is included in the source footprint. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaColumnAppend AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaColumnOtherObservations.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaColumnAppend
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaColumnOtherObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortLevelObservation.
Local Opaque U W.
Theorem sort_frame_level_tier rows m mf t u vs j i q :
  ColumnAppendObservation CSort 59 m mf t vs j i q -> U t<2 -> U u<2 ->
  LevelTierObserved rows m u -> LevelTierObserved rows mf u.
Proof.
  intros Frame T V Obs.
  assert (Counts:forall c,c<>CSort -> count (constructorSchema c) mf u=count (constructorSchema c) m u).
  { intros c Different; eapply column_push_other_count; [exact Frame|discriminate|congruence|exact T|exact V]. }
  constructor.
  - change (readWord mf (tier0 1) (add (W 8) u)) with (count (constructorSchema CZero) mf u).
    rewrite (Counts CZero ltac:(discriminate)); exact (zero_count rows m u Obs).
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
Theorem sort_frame_level_observed graph m mf t vs j i q :
  ColumnAppendObservation CSort 59 m mf t vs j i q -> U t<2 ->
  LevelObserved graph m -> LevelObserved graph mf.
Proof.
  intros Frame T [Flag [P S]]; split.
  - rewrite (column_push_open_flag CSort 59 m mf t vs j i q Frame ltac:(discriminate) T); exact Flag.
  - split; eapply sort_frame_level_tier; try eassumption; reflexivity.
Qed.
Print Assumptions sort_frame_level_observed.
End AguaLArenaSortLevelObservation.
