(** Complete actual parameter interning yields exactly the checker's LParam,
    with finite evaluation and its physical parameter hasParam metadata. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke AguaLArenaParamInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaParamCallProtected AguaLArenaLevelNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaWordAppend AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaWordPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction AguaLArenaLevelSyntax AguaLArenaParamSemanticPost AguaLArenaParamInternInvoke AguaLArenaParamInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaParamCallProtected AguaLArenaLevelNames.
Unset Implicit Arguments.
Module AguaLArenaParamNamedSyntax.
Theorem param_named_syntax names namesFuel graph p fuel name findName pushName pb sb state key named on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) ->
  denoteMemorySyntaxName (heap state) namesFuel key=Some named -> WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',
    values=[value] /\ LevelViewsExtend graph graph' /\ LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    WordStore word LevelKind (constructorSchema CParam) fnvWord (heap final) (levelScratchOpen graph')
      (paramRows (persistentLevels graph')) (paramRows (scratchLevels graph')) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' 1 value=Some (Syntax.LParam named) /\
    levelHasParam arenaTagTable (heap final) value=W 1.
Proof.
  intros Names Built Obs Key Bases Store Find Push Lookup Run.
  destruct (param_call_names names p fuel name findName pushName pb sb state key on _ _ values final
    Names Store Find Push Lookup Run) as [Names' Reads].
  destruct (param_intern_syntax (denoteMemorySyntaxName (heap state) namesFuel) graph p fuel name findName pushName
    pb sb state key named on values final Built Obs Key Bases Store Find Push Lookup Run)
    as [Locals [value [graph' [Values [Views [Built' [Obs' [Store' [Eval Meta]]]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph';
    split; [exact Values|]; split; [exact Views|]; split; [exact Built'|]; split; [exact Obs'|];
    split; [exact Store'|]; split; [|exact Meta].
  unfold denoteSyntaxLevel in *.
  rewrite (name_decoder_congruence Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel)
    (denoteMemorySyntaxName (heap state) namesFuel) graph'); [exact Eval|].
  intro h; unfold denoteMemorySyntaxName; rewrite Reads; reflexivity.
Qed.
Print Assumptions param_named_syntax.
End AguaLArenaParamNamedSyntax.
