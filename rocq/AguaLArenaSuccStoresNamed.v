(** The actual parameter intern uses a name decoded from the incoming heap.
    Its returned parameter decodes that same name from the final heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaHandleTagTable AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaSuccFullPost AguaLArenaSuccInvokeFull AguaLArenaLevelStores AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaSuccCallNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaHandleTagTable AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaSuccFullPost AguaLArenaSuccInvokeFull AguaLArenaLevelStores AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaSuccCallNames.
Unset Implicit Arguments.
Module AguaLArenaSuccStoresNamed.
Theorem succ_stores_named names namesFuel graph p fuel name findName pushName pb sb state key child values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) ->
  LevelDenotes nameTree (denoteMemoryName (heap state) namesFuel) graph key child -> WordBases (constructorSchema CSucc) pb sb ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    exists value,values=[value] /\ SuccFullPost nameTree (denoteMemoryName (heap final) namesFuel) graph child value (heap final).
Proof.
  intros Names Built Stores Key Bases Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  pose proof (proj1 (proj2 Stores)) as Store.
  destruct (succ_call_names_preserved names arenaTagTable p fuel name findName pushName pb sb state key (levelScratchOpen graph) _ _ values final
    Names (proj1 Store) Find Push Lookup Run) as [_ [Names' Readback]].
  destruct (succ_invoke_full nameTree (denoteMemoryName (heap state) namesFuel) graph p fuel name findName pushName
    pb sb state key child (levelScratchOpen graph) values final Stores Built Obs Key Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Store' D]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value; split; [exact Values|]; exists graph'.
  split; [exact Views|]; split; [exact Built'|]; split; [exact Store'|].
  eapply level_denotes_extend; [|intros h node dd V; exact V|exact D].
  intros h n E; rewrite Readback; exact E.
Qed.
Print Assumptions succ_stores_named.
End AguaLArenaSuccStoresNamed.
