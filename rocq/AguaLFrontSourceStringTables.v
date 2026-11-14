(** Exact decoded frontend tables survive string-pool allocation. Their
    physical IDs and name/level interpretations are both preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaNameGraphExtension AguaLArenaNameLevelState
  AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBounded AguaLFrontStringWriteFrame
  AguaLFrontStringStateFrame AguaLFrontStringIdFrame AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontNameTableFrame AguaLFrontLevelTableFrame AguaLFrontEscapeLoopCode AguaLFrontEscapeTail
  AguaLFrontStrPutAllocation AguaLFrontStrPutPool.
Import ListNotations X64Words AguaL AguaLArenaNameGraphExtension AguaLArenaNameLevelState AguaLArenaPool
  AguaLArenaPoolPrefix AguaLArenaNamePoolBounded AguaLFrontStringWriteFrame AguaLFrontStringStateFrame
  AguaLFrontStringIdFrame AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNameTableFrame AguaLFrontLevelTableFrame AguaLFrontEscapeLoopCode AguaLFrontEscapeTail
  AguaLFrontStrPutAllocation AguaLFrontStrPutPool.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceStringTables.
Theorem string_source_tables names levels before after nameHandles nameValues levelHandles levelValues :
  StringWriteFrame before after -> PoolPrefixAgree before after(poolTop before) -> NamePoolBounded before ->
  NameLevelState names levels before -> FrontNameTable before nameHandles nameValues ->
  FrontLevelTable levels before levelHandles levelValues ->
  NameLevelState names levels after /\ FrontNameTable after nameHandles nameValues /\
    FrontLevelTable levels after levelHandles levelValues.
Proof.
  intros Frame Prefix Bounds State Names Levels.
  pose proof(string_shared_state_frame names levels before after Frame Prefix Bounds State)as After.
  destruct(string_front_tables_frame before after Frame)as[NameFrame LevelFrame].
  split;[exact After|split].
  - exact(front_name_table_frame names names before after nameHandles nameValues
      (state_names _ _ _ State)(state_names _ _ _ After)(fun _ _ H=>H)NameFrame Names).
  - exact(front_level_table_names_frame names names levels before after levelHandles levelValues
      (state_names _ _ _ State)(state_names _ _ _ After)(fun _ _ H=>H)(state_levels _ _ _ After)LevelFrame Levels).
Qed.
Theorem str_put_source_tables names levels p fuel classes name escapeName utf8Name state start ending values final
    nameHandles nameValues levelHandles levelValues :
  lookup p name=Some(exactStrPutEscape classes escapeName utf8Name) ->
  EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
  PoolOK(heap state) -> NamePoolBounded(heap state) -> NameLevelState names levels(heap state) ->
  FrontNameTable(heap state)nameHandles nameValues -> FrontLevelTable levels(heap state)levelHandles levelValues ->
  invoke p(exec p fuel)name[start;ending]state=Ok(values,final) ->
  NameLevelState names levels(heap final) /\ NamePoolBounded(heap final) /\
  FrontNameTable(heap final)nameHandles nameValues /\ FrontLevelTable levels(heap final)levelHandles levelValues.
Proof.
  intros Lookup Read Write OK Bounds State Names Levels Run.
  destruct(str_put_allocation p fuel classes name escapeName utf8Name state start ending values final
    Lookup Read Write OK Run)as[count[Values[Frame[Top[Unsigned Room]]]]].
  pose proof(str_put_pool_prefix p fuel classes name escapeName utf8Name state start ending values final
    Lookup Read Write OK Run)as Prefix.
  destruct(string_source_tables names levels(heap state)(heap final)nameHandles nameValues levelHandles levelValues
    Frame Prefix Bounds State Names Levels)as[After Tables].
  split;[exact After|split;[|exact Tables]].
  eapply string_write_pool_bounded;[exact Frame|rewrite Unsigned;pose proof(U_range count);lia|exact Bounds].
Qed.
Print Assumptions string_source_tables.
Print Assumptions str_put_source_tables.
End AguaLFrontSourceStringTables.
