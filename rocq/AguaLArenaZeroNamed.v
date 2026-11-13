(** Complete zero interning uses the final heap name decoder and preserves all name stores. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaZeroInternSemantic.
Import ListNotations X64Words AguaL AguaLStage AguaLArenaSchema AguaLArenaNullaryFind
  AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode
  AguaLArenaHandle AguaLArenaSchemas AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelConstruction AguaLArenaZeroSemanticPost AguaLArenaZeroInternSemantic.
From ConLeche Require Import AguaLArenaZeroInternInvoke AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaZeroCallNames.
Import AguaLArenaZeroInternInvoke AguaLArenaNameDenotation AguaLArenaNameStores AguaLArenaNameMemoryReadback AguaLArenaZeroCallNames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroNamed.
Theorem zero_intern_named names namesFuel graph p fuel name findName pushName growth s on values final :
  NameStores names (heap s) -> LevelConstructed graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ NameStores names (heap final) /\
    exists value,values=[value] /\ ZeroPost nameTree (denoteMemoryName (heap final) namesFuel) graph value (heap final).
Proof.
  intros Names Built Obs Store Find Push Lookup Run.
  destruct (zero_call_names_preserved names p fuel name findName pushName growth s on _ _ values final
    Names Store Find Push Lookup Run) as [Locals [Names' Reads]].
  destruct (zero_intern_invoke nameTree (denoteMemoryName (heap final) namesFuel) graph p fuel name findName pushName
    growth s on values final Built Obs Store Find Push Lookup Run) as [_ Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions zero_intern_named.
End AguaLArenaZeroNamed.
