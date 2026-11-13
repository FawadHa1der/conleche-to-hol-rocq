(** The two complete frontend table footprints form a compositional frame. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend AguaLArenaProtectedAppend
  AguaLFrontTableFrame AguaLFrontTableStoreFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout AguaLArenaProtectedMemos
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaAppend AguaLArenaProtectedAppend
  AguaLFrontTableFrame AguaLFrontTableStoreFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontAllTableFrame.
Definition FrontTablesFrame before after :=
  FrontTableFrame 64 (W 70) (MemoSchema 72 (W 64)) before after /\
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) before after.
Theorem front_tables_refl m : FrontTablesFrame m m.
Proof. split;apply front_table_frame_refl. Qed.
Theorem front_tables_trans before middle after :
  FrontTablesFrame before middle -> FrontTablesFrame middle after -> FrontTablesFrame before after.
Proof. intros [A B] [C D];split;eapply front_table_frame_trans;eassumption. Qed.
Theorem front_tables_append c m tier values j i q : U tier<2 ->
  FrontTablesFrame m (appendRecord (constructorSchema c) m tier values j i q).
Proof.
  intro Tier;pose proof (append_constructor_frame c m tier values j i q Tier) as Frame.
  split;[eapply constructor_name_table_frame|eapply constructor_level_table_frame];exact Frame.
Qed.
Theorem front_table_array_words array counter schema before after :
  words after (tier0 array)=words before (tier0 array) ->
  words after (tier0 (memoArray schema))=words before (tier0 (memoArray schema)) ->
  words after (tier0 1)=words before (tier0 1) -> FrontTableFrame array counter schema before after.
Proof.
  intros Dense Memo Control;constructor;[exact Dense|unfold readWord;rewrite Control;reflexivity|].
  split;[exact Memo|split;[unfold readWord;rewrite Control;reflexivity|rewrite Control;reflexivity]].
Qed.
Theorem front_tables_array_words before after :
  words after (tier0 64)=words before (tier0 64) ->
  words after (tier0 65)=words before (tier0 65) ->
  words after (tier0 72)=words before (tier0 72) ->
  words after (tier0 73)=words before (tier0 73) ->
  words after (tier0 1)=words before (tier0 1) -> FrontTablesFrame before after.
Proof. intros N L NS LS C;split;apply front_table_array_words;assumption. Qed.
Print Assumptions front_tables_append.
Print Assumptions front_tables_array_words.
End AguaLFrontAllTableFrame.
