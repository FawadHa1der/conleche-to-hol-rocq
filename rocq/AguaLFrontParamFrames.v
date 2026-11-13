(** Actual level-parameter interning preserves both complete frontend ID
    stores, including real exact-word hash-table growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelState AguaLArenaFindRenaming
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaParamCallProtected
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaLevelGraph AguaLArenaLevelStores AguaLArenaNameLevelState AguaLArenaFindRenaming
  AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaParamCallProtected
  AguaLFrontTableFrame AguaLFrontTableStoreFrame AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamFrames.
Theorem front_param_tables_frame names levels p fuel name findName pushName pb sb state key values final :
  NameLevelState names levels (heap state) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok(values,final) ->
  FrontTableFrame 64 (W 70) (MemoSchema 72 (W 64)) (heap state) (heap final) /\
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) (heap state) (heap final).
Proof.
  intros State Find Push Lookup Run.
  pose proof (proj2(proj2(proj2(proj2(state_levels _ _ _ State))))) as Store.
  destruct (param_call_protected p fuel name findName pushName pb sb state key (levelScratchOpen levels)
    (paramRows(persistentLevels levels)) (paramRows(scratchLevels levels)) values final Store Find Push Lookup Run) as [_ Frame].
  split;[eapply constructor_name_table_frame|eapply constructor_level_table_frame];exact Frame.
Qed.
Print Assumptions front_param_tables_frame.
End AguaLFrontParamFrames.
