(** Preserve decoded source name tables across a real arena graph extension,
    using an independent physical frame for the ID storage. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemoLayout AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLFrontTableFrame AguaLFrontNameMeaning AguaLFrontDecodedIds AguaLFrontNameTable.
Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaNameGraphExtension AguaLArenaNameStores
  AguaLFrontTableFrame AguaLFrontNameMeaning AguaLFrontDecodedIds AguaLFrontNameTable.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNameTableFrame.
Theorem front_name_table_frame names names' before after handles values :
  NameStores names before -> NameStores names' after -> NameViewsExtend names names' ->
  FrontTableFrame 64 (W 70) (MemoSchema 72 (W 64)) before after ->
  FrontNameTable before handles values -> FrontNameTable after handles values.
Proof.
  intros Before After Views Frame [Table Decoded];split.
  - eapply front_table_frame_relation;[exact Frame|exact Table].
  - eapply decoded_ids_preserve;[|exact Decoded].
    intros h name Read;exact (front_name_meaning_extend names names' before after h name Before After Views Read).
Qed.
Print Assumptions front_name_table_frame.
End AguaLFrontNameTableFrame.
