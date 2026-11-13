(** Physical level-ID storage and successful exact level decoding are
    preserved when a name constructor extends the shared name graph. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaMemoLayout AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaLevelStores AguaLFrontTableFrame AguaLFrontLevelMeaning AguaLFrontDecodedIds AguaLFrontLevelTable.
Import X64Words AguaLArenaMemoLayout AguaLArenaNameGraphExtension AguaLArenaNameStores AguaLArenaLevelStores
  AguaLFrontTableFrame AguaLFrontLevelMeaning AguaLFrontDecodedIds AguaLFrontLevelTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLevelTableFrame.
Theorem front_level_table_names_frame names names' levels before after handles values :
  NameStores names before -> NameStores names' after -> NameViewsExtend names names' ->
  LevelStores levels after ->
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) before after ->
  FrontLevelTable levels before handles values -> FrontLevelTable levels after handles values.
Proof.
  intros Before After Views Levels Frame [OldLevels [Table Decoded]].
  split;[exact Levels|split].
  - eapply front_table_frame_relation;[exact Frame|exact Table].
  - eapply decoded_ids_preserve;[|exact Decoded].
    intros h level Read;exact (front_level_meaning_names names names' levels before after h level Before After Views Read).
Qed.
Print Assumptions front_level_table_names_frame.
End AguaLFrontLevelTableFrame.
