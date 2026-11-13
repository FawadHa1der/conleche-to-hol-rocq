(** Complete actual binary interning produces the checker's exact LMax/LIMax
    constructors, finite decoder results, exact metadata and reusable stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationExtension AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccInternSyntax AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation
  AguaLArenaBinaryFullPost AguaLArenaBinaryInvokeFull AguaLArenaLevelStores AguaLArenaBinaryInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaBinaryCallNames AguaLArenaLevelNames.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelDenotationExtension AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccInternSyntax AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation
  AguaLArenaBinaryFullPost AguaLArenaBinaryInvokeFull AguaLArenaLevelStores AguaLArenaBinaryInternSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax AguaLArenaBinaryCallNames AguaLArenaLevelNames.
Unset Implicit Arguments.
Module AguaLArenaBinaryStoresSyntax.
Theorem binary_stores_syntax names namesFuel graph imax p fuel name findName pushName pb sb state a b u v depthA depthB values final :
  NameStores names (heap state) -> LevelConstructed graph -> LevelStores graph (heap state) ->
  denoteSyntaxLevel (denoteMemorySyntaxName (heap state) namesFuel) graph depthA a=Some u -> denoteSyntaxLevel (denoteMemorySyntaxName (heap state) namesFuel) graph depthB b=Some v ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ NameStores names (heap final) /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelStores graph' (heap final) /\
    denoteSyntaxLevel (denoteMemorySyntaxName (heap final) namesFuel) graph' (Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree u)) (treeDepth Syntax.Name (syntaxToTree v)))) value=
      Some (binarySyntax imax u v) /\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u || syntaxHasParam v).
Proof.
  intros Names Built Stores ReadA ReadB Bases Find Push Lookup Run.
  pose proof (level_stores_observed graph (heap state) Stores) as Obs.
  assert (Store:PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x)
    fnvPair (heap state) (levelScratchOpen graph) (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax)).
  { destruct imax; [exact (proj1 (proj2 (proj2 (proj2 Stores))))|exact (proj1 (proj2 (proj2 Stores)))]. }
  destruct (binary_call_names_preserved names imax arenaTagTable p fuel name findName pushName pb sb state a b (levelScratchOpen graph) _ _ values final
    Names Store Find Push Lookup Run) as [_ [Names' Reads]].
  assert (A:LevelDenotes Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph a (syntaxToTree u)).
  { eapply level_denotes_extend; [|intros h n d V;exact V|exact (syntax_input_denotes _ graph depthA a u ReadA)].
    intros h n E; unfold denoteMemorySyntaxName in *; rewrite Reads; exact E. }
  assert (B:LevelDenotes Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph b (syntaxToTree v)).
  { eapply level_denotes_extend; [|intros h n d V;exact V|exact (syntax_input_denotes _ graph depthB b v ReadB)].
    intros h n E; unfold denoteMemorySyntaxName in *; rewrite Reads; exact E. }
  destruct (binary_invoke_full Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph imax p fuel name findName pushName
    pb sb state a b (syntaxToTree u) (syntaxToTree v) (levelScratchOpen graph) values final Stores Built Obs A B Bases Store Find Push Lookup Run)
    as [Locals [value [Values [graph' [Views [Built' [Stores' D]]]]]]].
  split; [exact Locals|]; split; [exact Names'|]; exists value,graph'; split; [exact Values|];
    split; [exact Views|]; split; [exact Built'|]; split; [exact Stores'|]; split.
  - assert (Eval:denoteLevel Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph'
      (Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree u)) (treeDepth Syntax.Name (syntaxToTree v)))) value=
      Some (binaryTree Syntax.Name imax (syntaxToTree u) (syntaxToTree v))).
    { apply denote_level_complete; [exact D|destruct imax; apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; destruct imax; cbn [option_map binaryTree treeToSyntax binarySyntax];
      now rewrite !syntax_tree_roundtrip.
  - assert (HP:forall x,syntaxHasParam x=treeHasParam Syntax.Name (syntaxToTree x)).
    { intro x; rewrite <-(syntax_tree_hasparam (syntaxToTree x)),syntax_tree_roundtrip; reflexivity. }
    rewrite !HP.
    pose proof (constructed_level_hasparam Syntax.Name (denoteMemorySyntaxName (heap final) namesFuel) graph' (heap final) value
      (binaryTree Syntax.Name imax (syntaxToTree u) (syntaxToTree v)) Built' (level_stores_observed graph' (heap final) Stores') D) as Metadata.
    destruct imax; exact Metadata.
Qed.
Print Assumptions binary_stores_syntax.
End AguaLArenaBinaryStoresSyntax.
