(** Complete actual parameter interning yields exactly the checker's LParam,
    with finite evaluation and its physical parameter hasParam metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamFullPost AguaLArenaParamInvokeFull AguaLArenaLevelStores AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaParamCallProtected.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamFullPost AguaLArenaParamInvokeFull AguaLArenaLevelStores AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaParamCallProtected.
Unset Implicit Arguments.
Module AguaLArenaParamStoresSyntax.
Theorem param_stores_syntax names namesFuel graph p fuel name findName pushName pb sb state key named values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) ->
  denoteMemorySyntaxName (heap state) namesFuel key=Some named -> WordBases (constructorSchema CParam) pb sb ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelStores graph' (heap final) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' 1 value=Some (Syntax.LParam named) /\
    levelHasParam arenaTagTable (heap final) value=W 1.
Proof.
  intros Names Built Stores Name Bases Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  pose proof (proj2 (proj2 (proj2 (proj2 Stores)))) as Store.
  destruct (param_call_names names p fuel name findName pushName pb sb state key (levelScratchOpen graph) _ _ values final
    Names Store Find Push Lookup Run) as [Names' Readback].
  assert (FinalName:denoteMemorySyntaxName (heap final) namesFuel key=Some named).
  { unfold denoteMemorySyntaxName in *; rewrite Readback; exact Name. }
  destruct (param_invoke_full Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph p fuel name findName pushName
    pb sb state key named (levelScratchOpen graph) values final Stores Built Obs FinalName Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Stores' D]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph'; split; [exact Values|];
    split; [exact Views|]; split; [exact Built'|]; split; [exact Stores'|]; split.
  - assert (Eval:denoteLevel Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph' 1 value=Some (TreeParam named)).
    { apply denote_level_complete; [exact D|apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; reflexivity.
  - exact (constructed_level_hasparam Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph' (heap final) value
      (TreeParam named) Built' (level_stores_observed graph' (heap final) Stores') D).
Qed.
Print Assumptions param_stores_syntax.
End AguaLArenaParamStoresSyntax.
