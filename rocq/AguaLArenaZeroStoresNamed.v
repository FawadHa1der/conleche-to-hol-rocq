(** Complete zero interning uses the final heap name decoder and preserves all name stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaZeroInternSemantic.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaZeroInternSemantic.
From ConLeche Require Import AguaLArenaZeroInvokeFull AguaLArenaZeroFullPost AguaLArenaLevelStores AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaZeroCallNames.
Import AguaLArenaZeroInvokeFull AguaLArenaZeroFullPost AguaLArenaLevelStores AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaZeroCallNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroStoresNamed.
Theorem zero_stores_named names namesFuel graph p fuel name findName pushName growth s values final :
  NameStores names (heap s) -> LevelConstructed graph -> LevelStores graph (heap s) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ NameStores names (heap final) /\
    exists value,values=[value] /\ ZeroFullPost nameTree (denoteMemoryName (heap final) namesFuel) graph value (heap final).
Proof.
  intros Names Built Stores Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap s) Stores) as Obs.
  pose proof (proj1 Stores) as Store.
  destruct (zero_call_names_preserved names p fuel name findName pushName growth s (levelScratchOpen graph) _ _ values final
    Names Store Find Push Lookup Run) as [Locals [Names' Reads]].
  destruct (zero_invoke_full nameTree (denoteMemoryName (heap final) namesFuel) graph p fuel name findName pushName
    growth s (levelScratchOpen graph) values final Stores Built Obs Store Find Push Lookup Run) as [_ Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions zero_stores_named.
End AguaLArenaZeroStoresNamed.
