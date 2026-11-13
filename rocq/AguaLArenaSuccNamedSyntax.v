(** The actual successor intern call produces the checker's exact LSucc
    constructor. Name decoding remains a separate preserved interface. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke AguaLArenaSuccInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaSuccCallNames AguaLArenaLevelNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke AguaLArenaSuccInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaSuccCallNames AguaLArenaLevelNames.
Unset Implicit Arguments.
Module AguaLArenaSuccNamedSyntax.
Theorem succ_named_syntax names namesFuel graph p fuel name findName pushName pb sb state key u depth on values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelObserved graph (heap state) -> denoteSyntaxLevel (denoteMemorySyntaxName (heap state) namesFuel) graph depth key=Some u ->
  WordBases (constructorSchema CSucc) pb sb ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap final) (levelScratchOpen graph')
      (succRows (persistentLevels graph')) (succRows (scratchLevels graph')) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' (Datatypes.S (treeDepth Syntax.Name (syntaxToTree u))) value=Some (Syntax.LSucc u) /\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u).
Proof.
  intros Names Built Obs Read Bases Store Find Push Lookup Run.
  destruct (succ_call_names_preserved names arenaTagTable p fuel name findName pushName pb sb state key on _ _ values final
    Names (proj1 Store) Find Push Lookup Run) as [_ [Names' Reads]].
  destruct (succ_intern_syntax (denoteMemorySyntaxName (heap state) namesFuel) graph p fuel name findName pushName
    pb sb state key u depth on values final Built Obs Read Bases Store Find Push Lookup Run)
    as [Locals [value [graph' [Values [Views [Built' [Obs' [Store' [Eval Meta]]]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph';
    split; [exact Values|]; split; [exact Views|]; split; [exact Built'|]; split; [exact Obs'|];
    split; [exact Store'|]; split; [|exact Meta].
  unfold denoteSyntaxLevel in *.
  rewrite (name_decoder_congruence Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel)
    (denoteMemorySyntaxName (heap state) namesFuel) graph'); [exact Eval|].
  intro h; unfold denoteMemorySyntaxName; rewrite Reads; reflexivity.
Qed.
Print Assumptions succ_named_syntax.
End AguaLArenaSuccNamedSyntax.
