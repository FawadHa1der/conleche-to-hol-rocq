(** The actual parameter intern uses a name decoded from the incoming heap.
    Its returned parameter decodes that same name from the final heap. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaParamFullPost AguaLArenaParamInvokeFull AguaLArenaLevelStores AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaParamCallProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaParamFullPost AguaLArenaParamInvokeFull AguaLArenaLevelStores AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaParamCallProtected.
Unset Implicit Arguments.
Module AguaLArenaParamStoresNamed.
Theorem param_stores_named names namesFuel graph p fuel name findName pushName pb sb state key named values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) ->
  denoteMemoryName (heap state) namesFuel key=Some named -> WordBases (constructorSchema CParam) pb sb ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    exists value,values=[value] /\ ParamFullPost nameTree (denoteMemoryName (heap final) namesFuel) graph named value (heap final).
Proof.
  intros Names Built Stores Key Bases Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  pose proof (proj2 (proj2 (proj2 (proj2 Stores)))) as Store.
  destruct (param_call_names names p fuel name findName pushName pb sb state key (levelScratchOpen graph) _ _ values final
    Names Store Find Push Lookup Run) as [Names' Readback].
  assert (FinalKey:denoteMemoryName (heap final) namesFuel key=Some named) by (rewrite Readback; exact Key).
  destruct (param_invoke_full nameTree (denoteMemoryName (heap final) namesFuel) graph p fuel name findName pushName
    pb sb state key named (levelScratchOpen graph) values final Stores Built Obs FinalKey Bases Store Find Push Lookup Run)
    as [Locals Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions param_stores_named.
End AguaLArenaParamStoresNamed.
