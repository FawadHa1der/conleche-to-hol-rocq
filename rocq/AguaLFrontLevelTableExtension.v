(** The complete decoded frontend level table survives physical level arena
    extension when the independent ID-store footprint is preserved. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaMemoLayout AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaLevelGraphExtension AguaLArenaLevelStores AguaLFrontTableFrame
  AguaLFrontDecodedIds AguaLFrontLevelTable AguaLFrontLevelExtension.
Import X64Words AguaLArenaMemoLayout AguaLArenaNameGraphExtension AguaLArenaNameStores
  AguaLArenaLevelGraphExtension AguaLArenaLevelStores AguaLFrontTableFrame
  AguaLFrontDecodedIds AguaLFrontLevelTable AguaLFrontLevelExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLevelTableExtension.
Theorem front_level_table_extend names names' levels levels' before after handles values :
  NameStores names before -> NameStores names' after -> NameViewsExtend names names' ->
  LevelViewsExtend levels levels' -> LevelStores levels' after ->
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) before after ->
  FrontLevelTable levels before handles values -> FrontLevelTable levels' after handles values.
Proof.
  intros Names Names' NameViews LevelViews Levels Frame [Old [Table Decoded]].
  split;[exact Levels|split].
  - eapply front_table_frame_relation;[exact Frame|exact Table].
  - eapply decoded_ids_preserve;[|exact Decoded].
    intros h level Read;exact (front_level_meaning_extend names names' levels levels' before after h level
      Names Names' NameViews LevelViews Read).
Qed.
Print Assumptions front_level_table_extend.
End AguaLFrontLevelTableExtension.
