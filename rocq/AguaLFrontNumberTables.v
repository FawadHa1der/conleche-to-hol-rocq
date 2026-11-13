(** Numeric-name construction composes finite heap decoding, shared arena
    preservation and both source ID tables for the actual frontend operation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaNameLevelState AguaLArenaNameLevelCalls AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
  AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLFrontNumberFrames
  AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNameTableFrame AguaLFrontLevelTableFrame.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaWordInternModel AguaLArenaNameDenotation AguaLArenaNameDenotationProof AguaLArenaNameGraph AguaLArenaNameGraphExtension
  AguaLArenaNameStores AguaLArenaNameLevelState AguaLArenaNameLevelCalls AguaLArenaNameSyntax AguaLArenaNameMemorySyntax
  AguaLArenaNumberFindCode AguaLArenaNumberPushCode AguaLArenaNumberInternCode AguaLFrontNumberFrames
  AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelTable AguaLFrontNameTableFrame AguaLFrontLevelTableFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumberTables.
Theorem front_number_tables names levels parent p fuel name findName pushName pb sb state pre num returned final
    nameHandles nameValues levelHandles levelValues :
  NameLevelState names levels (heap state) -> FrontNameMeaning (heap state) pre parent ->
  FrontNameTable (heap state) nameHandles nameValues -> FrontLevelTable levels (heap state) levelHandles levelValues ->
  WordBases (constructorSchema CNum) pb sb ->
  lookup p findName=Some exactNumberFind -> lookup p pushName=Some completeNumberPush ->
  lookup p name=Some (exactNumberIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [pre;num] state=Ok(returned,final) ->
  locals final=locals state /\ exists value names',returned=[value] /\ NameViewsExtend names names' /\
  NameLevelState names' levels (heap final) /\
  FrontNameTable (heap final) nameHandles nameValues /\ FrontLevelTable levels (heap final) levelHandles levelValues /\
  FrontNameMeaning (heap final) value (Syntax.NNum parent (Z.to_nat(U num))).
Proof.
  intros State [parentFuel Parent] NameTable LevelTable Bases Find Push Lookup Run.
  pose proof (name_memory_syntax_sound names (heap state) parentFuel pre parent (state_names _ _ _ State) Parent) as ParentD.
  destruct (front_number_tables_frame names levels (syntaxToName parent) p fuel name findName pushName pb sb
    state pre num returned final State ParentD Bases Find Push Lookup Run) as [NameFrame LevelFrame].
  destruct (number_shared_state levels names (syntaxToName parent) p fuel name findName pushName pb sb
    state pre num returned final State ParentD Bases Find Push Lookup Run)
    as [Locals [value [Values [names' [Views [After [Denotes Preserve]]]]]]].
  split;[exact Locals|exists value,names';split;[exact Values|split;[exact Views|split;[exact After|]]]].
  split.
  - exact (front_name_table_frame names names' (heap state) (heap final) nameHandles nameValues
      (state_names _ _ _ State) (state_names _ _ _ After) Views NameFrame NameTable).
  - split.
    + exact (front_level_table_names_frame names names' levels (heap state) (heap final) levelHandles levelValues
        (state_names _ _ _ State) (state_names _ _ _ After) Views (state_levels _ _ _ After) LevelFrame LevelTable).
    + exists (nameDepth (syntaxToName (Syntax.NNum parent (Z.to_nat(U num))))).
      apply (name_memory_syntax_complete names' (heap final));[exact (state_names _ _ _ After)|exact Denotes|apply Nat.le_refl].
Qed.
Print Assumptions front_number_tables.
End AguaLFrontNumberTables.
