(** Complete actual zero interning yields exactly the checker's LZero,
    with finite evaluation and its physical zero hasParam metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaNullaryAppend AguaLArenaFindCode AguaLArenaNullaryPushCode AguaLArenaNullaryInternCode AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaZeroSemanticPost AguaLArenaZeroInternInvoke.
From ConLeche Require Import AguaLArenaZeroInternSyntax AguaLArenaZeroFullPost AguaLArenaZeroInvokeFull AguaLArenaLevelStores AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaZeroCallNames.
Import AguaLArenaZeroInternSyntax AguaLArenaZeroFullPost AguaLArenaZeroInvokeFull AguaLArenaLevelStores AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaZeroCallNames.
Unset Implicit Arguments.
Module AguaLArenaZeroStoresSyntax.
Theorem zero_stores_syntax names namesFuel graph p fuel name findName pushName growth state values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelStores graph' (heap final) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' 1 value=Some Syntax.LZero /\
    levelHasParam arenaTagTable (heap final) value=W 0.
Proof.
  intros Names Built Stores Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  pose proof (proj1 Stores) as Store.
  destruct (zero_call_names_preserved names p fuel name findName pushName growth state (levelScratchOpen graph) _ _ values final
    Names Store Find Push Lookup Run) as [Locals [Names' Reads]].
  destruct (zero_invoke_full Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph p fuel name findName pushName
    growth state (levelScratchOpen graph) values final Stores Built Obs Store Find Push Lookup Run)
    as [_ [value [Values [graph' [Views [Built' [Stores' D]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph'; split; [exact Values|];
    split; [exact Views|]; split; [exact Built'|]; split; [exact Stores'|]; split.
  - assert (Eval:denoteLevel Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph' 1 value=Some TreeZero).
    { apply denote_level_complete; [exact D|apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; reflexivity.
  - exact (constructed_level_hasparam Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph' (heap final) value
      TreeZero Built' (level_stores_observed graph' (heap final) Stores') D).
Qed.
Print Assumptions zero_stores_syntax.
End AguaLArenaZeroStoresSyntax.
