(** Complete actual zero interning yields exactly the checker's LZero,
    with finite evaluation and its physical zero hasParam metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke.
From ConLeche Require Import AguaLArenaZeroInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaZeroCallNames.
Import AguaLArenaZeroInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaZeroCallNames.
Unset Implicit Arguments.
Module AguaLArenaZeroNamedSyntax.
Theorem zero_named_syntax names namesFuel graph p fuel name findName pushName growth state on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    NullaryStore unit word LevelKind (constructorSchema CZero) (heap final) (levelScratchOpen graph')
      (zeroRows (persistentLevels graph')) (zeroRows (scratchLevels graph')) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' 1 value=Some Syntax.LZero /\
    levelHasParam arenaTagTable (heap final) value=W 0.
Proof.
  intros Names Built Obs Store Find Push Lookup Run.
  destruct (zero_call_names_preserved names p fuel name findName pushName growth state on _ _ values final
    Names Store Find Push Lookup Run) as [Locals [Names' Reads]].
  destruct (zero_intern_syntax (denoteMemorySyntaxName (heap final) namesFuel) graph p fuel name findName pushName
    growth state on values final Built Obs Store Find Push Lookup Run) as [_ Post].
  split; [exact Locals|]; split; assumption.
Qed.
Print Assumptions zero_named_syntax.
End AguaLArenaZeroNamedSyntax.
