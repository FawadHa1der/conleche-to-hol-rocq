(** Full actual max/imax intern calls return the recursively denoting binary
    level, restore all caller locals and retain the same physical packed store. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaBinaryInternSemantic AguaLArenaBinaryInternInvoke AguaLArenaLevelDenotationExtension AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaBinaryCallNames.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelConstruction
  AguaLArenaBinaryLevelObservation AguaLArenaBinarySemanticPost AguaLArenaBinaryInternSemantic AguaLArenaBinaryInternInvoke AguaLArenaLevelDenotationExtension AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaBinaryCallNames.
Unset Implicit Arguments.
Module AguaLArenaBinaryNamed.
Theorem binary_intern_named names namesFuel graph imax p fuel name findName pushName pb sb state a b left right on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  LevelDenotes nameTree (denoteMemoryName (heap state) namesFuel) graph a left -> LevelDenotes nameTree (denoteMemoryName (heap state) namesFuel) graph b right ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value,values=[value] /\ BinaryPost nameTree (denoteMemoryName (heap final) namesFuel) imax graph left right value (heap final).
Proof.
  intros Names Built Obs A B Bases Store Find Push Lookup Run.
  destruct (binary_call_names_preserved names imax arenaTagTable p fuel name findName pushName pb sb state a b on _ _ values final
    Names Store Find Push Lookup Run) as [_ [Names' Readback]].
  destruct (binary_intern_invoke nameTree (denoteMemoryName (heap state) namesFuel) graph imax p fuel name findName pushName
    pb sb state a b left right on values final Built Obs A B Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value; split; [exact Values|]; exists graph'.
  split; [exact Views|]; split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|].
  eapply level_denotes_extend; [|intros h node dd V; exact V|exact D].
  intros h n E; rewrite Readback; exact E.
Qed.
Print Assumptions binary_intern_named.
End AguaLArenaBinaryNamed.
