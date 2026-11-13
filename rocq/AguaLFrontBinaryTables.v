(** Complete max/imax interning composes physical level decoding and both
    frontend ID tables, preserving their meanings through actual growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaFindRenaming AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode
  AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaLevelGraph
  AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaBinaryStoresSyntax AguaLArenaBinaryInternSyntax AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax
  AguaLFrontAllTableFrame AguaLFrontBinaryInvokeFrame AguaLFrontLevelMeaning AguaLFrontLevelFuel
  AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNameTableFrame AguaLFrontLevelTableExtension.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaFindRenaming AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode
  AguaLArenaNameLevelState AguaLArenaNameGraphExtension AguaLArenaLevelGraphExtension AguaLArenaLevelGraph
  AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaBinaryStoresSyntax AguaLArenaBinaryInternSyntax AguaLArenaLevelDenotationProof AguaLArenaLevelSyntax
  AguaLFrontAllTableFrame AguaLFrontBinaryInvokeFrame AguaLFrontLevelMeaning AguaLFrontLevelFuel
  AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNameTableFrame AguaLFrontLevelTableExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinaryTables.
Theorem front_binary_tables names levels imax left right p fuel name findName pushName pb sb state a b returned final
    nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) ->
  FrontLevelMeaning levels (heap state) a left -> FrontLevelMeaning levels (heap state) b right ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  WordBases (constructorSchema(binaryConstructor imax)) pb sb ->
  lookup p findName=Some (exactKeyedFind (slotArray(constructorSchema(binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema(binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok(returned,final) ->
  locals final=locals state /\ exists value levels',returned=[value] /\ LevelViewsExtend levels levels' /\
  NameLevelState names levels' (heap final) /\
  FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels' (heap final) levelHandles levelValues /\
  FrontLevelMeaning levels' (heap final) value (binarySyntax imax left right).
Proof.
  intros State Left Right NameTable LevelTable Bases Find Push Lookup Run.
  destruct (front_level_pair_read names levels (heap state) a b left right (state_names _ _ _ State) Left Right)
    as [namesFuel [depthA [depthB [ReadA ReadB]]]].
  assert (Store:PackedColumnStore word LevelKind (constructorSchema(binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair (heap state) (levelScratchOpen levels) (binaryRows(persistentLevels levels) imax) (binaryRows(scratchLevels levels) imax)).
  { pose proof (state_levels _ _ _ State) as Stores;destruct imax;
      [exact (proj1(proj2(proj2(proj2 Stores))))|exact (proj1(proj2(proj2 Stores)))]. }
  destruct (front_binary_invoke_frame imax arenaTagTable p fuel name findName pushName pb sb state a b (levelScratchOpen levels)
    (binaryRows(persistentLevels levels) imax) (binaryRows(scratchLevels levels) imax) returned final Store Find Push Lookup Run)
    as [_ [NameFrame LevelFrame]].
  destruct (binary_stores_syntax names namesFuel levels imax p fuel name findName pushName pb sb state a b left right depthA depthB returned final
    (state_names _ _ _ State) (state_constructed _ _ _ State) (state_levels _ _ _ State) ReadA ReadB Bases Find Push Lookup Run)
    as [Locals [NamesAfter [value [levels' [Values [Views [BuiltAfter [LevelsAfter [Meaning Metadata]]]]]]]]].
  split;[exact Locals|exists value,levels';split;[exact Values|split;[exact Views|split;[constructor;assumption|]]]].
  split.
  - exact (front_name_table_frame names names (heap state) (heap final) nameHandles nameValues
      (state_names _ _ _ State) NamesAfter (fun h node Read=>Read) NameFrame NameTable).
  - split.
    + exact (front_level_table_extend names names levels levels' (heap state) (heap final) levelHandles levelValues
        (state_names _ _ _ State) NamesAfter (fun h node Read=>Read) Views LevelsAfter LevelFrame LevelTable).
    + exists namesFuel,(Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree left)) (treeDepth Syntax.Name (syntaxToTree right))));exact Meaning.
Qed.
Print Assumptions front_binary_tables.
End AguaLFrontBinaryTables.
