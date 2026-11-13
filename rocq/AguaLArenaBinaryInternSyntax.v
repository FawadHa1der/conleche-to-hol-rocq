(** Complete actual binary interning produces the checker's exact LMax/LIMax
    constructors, finite decoder results, exact metadata and reusable stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccInternSyntax AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation
  AguaLArenaBinarySemanticPost AguaLArenaBinaryInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaLevelColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairLevelInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccInternSyntax AguaLArenaBinaryLevelObservation AguaLArenaBinaryFreshDenotation
  AguaLArenaBinarySemanticPost AguaLArenaBinaryInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaBinaryInternSyntax.
Definition binarySyntax (imax:bool) u v := if imax then Syntax.LIMax u v else Syntax.LMax u v.
Theorem binary_intern_syntax names graph imax p fuel name findName pushName pb sb state a b u v depthA depthB on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  denoteSyntaxLevel names graph depthA a=Some u -> denoteSyntaxLevel names graph depthB b=Some v ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
      (heap final) (levelScratchOpen graph') (binaryRows (persistentLevels graph') imax) (binaryRows (scratchLevels graph') imax) /\
    denoteSyntaxLevel names graph' (Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree u)) (treeDepth Syntax.Name (syntaxToTree v)))) value=
      Some (binarySyntax imax u v) /\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u || syntaxHasParam v).
Proof.
  intros Built Obs ReadA ReadB Bases Store Find Push Lookup Run.
  destruct (binary_intern_invoke Syntax.Name names graph imax p fuel name findName pushName pb sb state a b
    (syntaxToTree u) (syntaxToTree v) on values final Built Obs
    (syntax_input_denotes names graph depthA a u ReadA) (syntax_input_denotes names graph depthB b v ReadB)
    Bases Store Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|]; split.
  - assert (Eval:denoteLevel Syntax.Name names graph'
      (Datatypes.S (Nat.max (treeDepth Syntax.Name (syntaxToTree u)) (treeDepth Syntax.Name (syntaxToTree v)))) value=
      Some (binaryTree Syntax.Name imax (syntaxToTree u) (syntaxToTree v))).
    { apply denote_level_complete; [exact D|destruct imax; apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval; destruct imax; cbn [option_map binaryTree treeToSyntax binarySyntax];
      now rewrite !syntax_tree_roundtrip.
  - assert (HP:forall x,syntaxHasParam x=treeHasParam Syntax.Name (syntaxToTree x)).
    { intro x; rewrite <-(syntax_tree_hasparam (syntaxToTree x)),syntax_tree_roundtrip; reflexivity. }
    rewrite !HP.
    pose proof (constructed_level_hasparam Syntax.Name names graph' (heap final) value
      (binaryTree Syntax.Name imax (syntaxToTree u) (syntaxToTree v)) Built' Obs' D) as Metadata.
    destruct imax; exact Metadata.
Qed.
Print Assumptions binary_intern_syntax.
End AguaLArenaBinaryInternSyntax.
