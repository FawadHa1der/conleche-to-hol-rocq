(** The actual successor intern call produces the checker's exact LSucc
    constructor. Name decoding remains a separate preserved interface. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationExtension AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccFullPost AguaLArenaSuccInvokeFull AguaLArenaLevelStores AguaLArenaSuccInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaSuccCallNames AguaLArenaLevelNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationExtension AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccFullPost AguaLArenaSuccInvokeFull AguaLArenaLevelStores AguaLArenaSuccInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaSuccCallNames AguaLArenaLevelNames.
Unset Implicit Arguments.
Module AguaLArenaSuccStoresSyntax.
Theorem succ_stores_syntax names namesFuel graph p fuel name findName pushName pb sb state key u depth values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) -> denoteSyntaxLevel (denoteMemorySyntaxName (heap state) namesFuel) graph depth key=Some u ->
  WordBases (constructorSchema CSucc) pb sb ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelStores graph' (heap final) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' (Datatypes.S (treeDepth Syntax.Name (syntaxToTree u))) value=Some (Syntax.LSucc u) /\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u).
Proof.
  intros Names Built Stores Read Bases Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  pose proof (proj1 (proj2 Stores)) as Store.
  destruct (succ_call_names_preserved names arenaTagTable p fuel name findName pushName pb sb state key (levelScratchOpen graph) _ _ values final
    Names (proj1 Store) Find Push Lookup Run) as [_ [Names' Reads]].
  assert (Child:LevelDenotes Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph key (syntaxToTree u)).
  { eapply level_denotes_extend; [|intros h n d V;exact V|exact (syntax_input_denotes _ graph depth key u Read)].
    intros h n E; unfold denoteMemorySyntaxName in *; rewrite Reads; exact E. }
  destruct (succ_invoke_full Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph p fuel name findName pushName
    pb sb state key (syntaxToTree u) (levelScratchOpen graph) values final Stores Built Obs Child Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Stores' D]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph'; split; [exact Values|];
    split; [exact Views|]; split; [exact Built'|]; split; [exact Stores'|]; split.
  - assert (Eval:denoteLevel Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph'
      (Datatypes.S (treeDepth Syntax.Name (syntaxToTree u))) value=Some (TreeSucc (syntaxToTree u))).
    { apply denote_level_complete; [exact D|apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; cbn [option_map treeToSyntax]; now rewrite syntax_tree_roundtrip.
  - assert (HP:syntaxHasParam u=treeHasParam Syntax.Name (syntaxToTree u)).
    { rewrite <-(syntax_tree_hasparam (syntaxToTree u)),syntax_tree_roundtrip; reflexivity. }
    rewrite HP; exact (constructed_level_hasparam Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph' (heap final) value
      (TreeSucc (syntaxToTree u)) Built' (level_stores_observed graph' (heap final) Stores') D).
Qed.
Print Assumptions succ_stores_syntax.
End AguaLArenaSuccStoresSyntax.
