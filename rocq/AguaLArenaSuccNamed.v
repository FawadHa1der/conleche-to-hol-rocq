(** The actual parameter intern uses a name decoded from the incoming heap.
    Its returned parameter decodes that same name from the final heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaHandleTagTable AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaSuccCallNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaColumnWordRelation AguaLArenaHandleTagTable AguaLArenaLevelColumnPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaSuccCallNames.
Unset Implicit Arguments.
Module AguaLArenaSuccNamed.
Theorem succ_intern_named names namesFuel graph p fuel name findName pushName pb sb state key child on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes nameTree (denoteMemoryName (heap state) namesFuel) graph key child -> WordBases (constructorSchema CSucc) pb sb ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    exists value,values=[value] /\ SuccPost nameTree (denoteMemoryName (heap final) namesFuel) graph child value (heap final).
Proof.
  intros Names Built Obs Key Bases Store Find Push Lookup Run.
  destruct (succ_call_names_preserved names arenaTagTable p fuel name findName pushName pb sb state key on _ _ values final
    Names (proj1 Store) Find Push Lookup Run) as [_ [Names' Readback]].
  destruct (succ_intern_invoke nameTree (denoteMemoryName (heap state) namesFuel) graph p fuel name findName pushName
    pb sb state key child on values final Built Obs Key Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value; split; [exact Values|]; exists graph'.
  split; [exact Views|]; split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|].
  eapply level_denotes_extend; [|intros h node dd V; exact V|exact D].
  intros h n E; rewrite Readback; exact E.
Qed.
Print Assumptions succ_intern_named.
End AguaLArenaSuccNamed.
