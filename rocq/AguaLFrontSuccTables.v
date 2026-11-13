(** Actual successor interning extends the physical level arena while
    preserving both decoded ID maps and returning exact source LSucc. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaSuccStoresSyntax AguaLArenaLevelColumnPushInvoke AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelSyntax AguaLArenaLevelDenotationProof
  AguaLFrontAllTableFrame AguaLFrontSuccInvokeFrame AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontNameTableFrame AguaLFrontLevelTableExtension.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode
  AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaSuccStoresSyntax AguaLArenaLevelColumnPushInvoke AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelSyntax AguaLArenaLevelDenotationProof
  AguaLFrontAllTableFrame AguaLFrontSuccInvokeFrame AguaLFrontNameMeaning AguaLFrontLevelMeaning AguaLFrontNameTable AguaLFrontLevelTable
  AguaLFrontNameTableFrame AguaLFrontLevelTableExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSuccTables.
Theorem front_succ_tables names levels child p fuel name findName pushName pb sb state key returned final
    nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) -> FrontLevelMeaning levels (heap state) key child ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  WordBases (constructorSchema CSucc) pb sb ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok(returned,final) ->
  locals final=locals state /\ exists value levels',returned=[value] /\ LevelViewsExtend levels levels' /\
  NameLevelState names levels' (heap final) /\
  FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
  FrontLevelMeaning levels' (heap final) value (Syntax.LSucc child).
Proof.
  intros State [namesFuel [depth Child]] NameTable LevelTable Bases Find Push Lookup Run.
  pose proof (proj1(proj1(proj2(state_levels _ _ _ State)))) as Store.
  destruct (front_succ_invoke_frame arenaTagTable p fuel name findName pushName pb sb state key (levelScratchOpen levels)
    (succRows(persistentLevels levels)) (succRows(scratchLevels levels)) returned final Store Find Push Lookup Run)
    as [_ [NameFrame LevelFrame]].
  destruct (succ_stores_syntax names namesFuel levels p fuel name findName pushName pb sb state key child depth returned final
    (state_names _ _ _ State) (state_constructed _ _ _ State) (state_levels _ _ _ State) Child Bases Find Push Lookup Run)
    as [Locals [NamesAfter [value [levels' [Values [Views [BuiltAfter [LevelsAfter [Meaning Metadata]]]]]]]]].
  split;[exact Locals|exists value,levels';split;[exact Values|split;[exact Views|split;[constructor;assumption|]]]].
  split.
  - exact (front_name_table_frame names names (heap state) (heap final) nameHandles nameValues
      (state_names _ _ _ State) NamesAfter (fun h node Read=>Read) NameFrame NameTable).
  - split.
    + exact (front_level_table_extend names names levels levels' (heap state) (heap final) levelHandles levelValues
        (state_names _ _ _ State) NamesAfter (fun h node Read=>Read) Views LevelsAfter LevelFrame LevelTable).
    + exists namesFuel,(Datatypes.S (treeDepth Syntax.Name (syntaxToTree child)));exact Meaning.
Qed.
Print Assumptions front_succ_tables.
End AguaLFrontSuccTables.
