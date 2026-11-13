(** Actual parameter interning extends the observed level graph, retains
    both decoded frontend maps, and returns the exact source LParam value. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaParamStoresSyntax
  AguaLFrontParamFrames AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontNameTableFrame AguaLFrontLevelTableExtension.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaParamStoresSyntax
  AguaLFrontParamFrames AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontNameTableFrame AguaLFrontLevelTableExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamTables.
Theorem front_param_tables names levels named p fuel name findName pushName pb sb state key returned final
    nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) -> FrontNameMeaning (heap state) key named ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  WordBases (constructorSchema CParam) pb sb ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok(returned,final) ->
  locals final=locals state /\ exists value levels',returned=[value] /\ LevelViewsExtend levels levels' /\
  NameLevelState names levels' (heap final) /\
  FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
  FrontLevelMeaning levels' (heap final) value (Syntax.LParam named).
Proof.
  intros State [namesFuel Named] NameTable LevelTable Bases Find Push Lookup Run.
  destruct (front_param_tables_frame names levels p fuel name findName pushName pb sb state key returned final
    State Find Push Lookup Run) as [NameFrame LevelFrame].
  destruct (param_stores_syntax names namesFuel levels p fuel name findName pushName pb sb state key named returned final
    (state_names _ _ _ State) (state_constructed _ _ _ State) (state_levels _ _ _ State) Named Bases Find Push Lookup Run)
    as [Locals [NamesAfter [value [levels' [Values [Views [BuiltAfter [LevelsAfter [Meaning Metadata]]]]]]]]].
  split;[exact Locals|exists value,levels';split;[exact Values|split;[exact Views|split;[constructor;assumption|]]]].
  split.
  - exact (front_name_table_frame names names (heap state) (heap final) nameHandles nameValues
      (state_names _ _ _ State) NamesAfter (fun h node Read=>Read) NameFrame NameTable).
  - split.
    + exact (front_level_table_extend names names levels levels' (heap state) (heap final) levelHandles levelValues
        (state_names _ _ _ State) NamesAfter (fun h node Read=>Read) Views LevelsAfter LevelFrame LevelTable).
    + exists namesFuel,1%nat;exact Meaning.
Qed.
Print Assumptions front_param_tables.
End AguaLFrontParamTables.
