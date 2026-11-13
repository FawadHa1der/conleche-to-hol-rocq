(** The actual parameter intern uses a name decoded from the incoming heap.
    Its returned parameter decodes that same name from the final heap. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaParamCallProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension AguaLArenaLevelConstruction
  AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke AguaLArenaNameDenotation AguaLArenaNameStores
  AguaLArenaNameMemoryReadback AguaLArenaParamCallProtected.
Unset Implicit Arguments.
Module AguaLArenaParamNamed.
Theorem param_intern_named names namesFuel graph p fuel name findName pushName pb sb state key named on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  denoteMemoryName (heap state) namesFuel key=Some named -> WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\
    exists value,values=[value] /\ ParamPost nameTree (denoteMemoryName (heap final) namesFuel) graph named value (heap final).
Proof.
  intros Names Built Obs Key Bases Store Find Push Lookup Run.
  destruct (param_call_names names p fuel name findName pushName pb sb state key on _ _ values final
    Names Store Find Push Lookup Run) as [Names' Readback].
  destruct (param_intern_invoke nameTree (denoteMemoryName (heap state) namesFuel) graph p fuel name findName pushName
    pb sb state key named on values final Built Obs Key Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value; split; [exact Values|]; exists graph'.
  split; [exact Views|]; split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|].
  eapply level_denotes_extend; [|intros h node dd V; exact V|exact D].
  intros h n E; rewrite Readback; exact E.
Qed.
Print Assumptions param_intern_named.
End AguaLArenaParamNamed.
