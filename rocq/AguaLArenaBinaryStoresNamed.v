(** Full actual max/imax intern calls return the recursively denoting binary
    level, restore all caller locals and retain the same physical packed store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryFullPost AguaLArenaBinaryInvokeFull AguaLArenaLevelStores AguaLArenaLevelDenotationExtension AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaBinaryCallNames.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinaryFullPost AguaLArenaBinaryInvokeFull AguaLArenaLevelStores AguaLArenaLevelDenotationExtension AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaBinaryCallNames.
Unset Implicit Arguments.
Module AguaLArenaBinaryStoresNamed.
Theorem binary_stores_named names namesFuel graph imax p fuel name findName pushName pb sb state a b left right values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) ->
  LevelDenotes nameTree (denoteMemoryName (heap state) namesFuel) graph a left -> LevelDenotes nameTree (denoteMemoryName (heap state) namesFuel) graph b right ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value,values=[value] /\ BinaryFullPost nameTree (denoteMemoryName (heap final) namesFuel) imax graph left right value (heap final).
Proof.
  intros Names Built Stores A B Bases Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  assert (Store:PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair (heap state) (levelScratchOpen graph) (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax)).
  { destruct imax; [exact (proj1 (proj2 (proj2 (proj2 Stores))))|exact (proj1 (proj2 (proj2 Stores)))]. }

  destruct (binary_call_names_preserved names imax arenaTagTable p fuel name findName pushName pb sb state a b (levelScratchOpen graph) _ _ values final
    Names Store Find Push Lookup Run) as [_ [Names' Readback]].
  destruct (binary_invoke_full nameTree (denoteMemoryName (heap state) namesFuel) graph imax p fuel name findName pushName
    pb sb state a b left right (levelScratchOpen graph) values final Stores Built Obs A B Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Store' D]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value; split; [exact Values|]; exists graph'.
  split; [exact Views|]; split; [exact Built'|]; split; [exact Store'|].
  eapply level_denotes_extend; [|intros h node dd V; exact V|exact D].
  intros h n E; rewrite Readback; exact E.
Qed.
Print Assumptions binary_stores_named.
End AguaLArenaBinaryStoresNamed.
