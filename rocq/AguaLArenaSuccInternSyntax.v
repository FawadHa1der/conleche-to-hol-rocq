(** The actual successor intern call produces the checker's exact LSucc
    constructor. Name decoding remains a separate preserved interface. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke AguaLArenaWordInternCode AguaLArenaWordInternModel
  AguaLArenaLevelGraph AguaLArenaLevelGraphExtension AguaLArenaLevelPhysical AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations AguaLArenaLevelConstruction AguaLArenaLevelSyntax
  AguaLArenaSuccSemanticPost AguaLArenaSuccInternInvoke.
Unset Implicit Arguments.
Module AguaLArenaSuccInternSyntax.
Theorem syntax_input_denotes names graph depth key u : denoteSyntaxLevel names graph depth key=Some u ->
  LevelDenotes Syntax.Name names graph key (syntaxToTree u).
Proof.
  unfold denoteSyntaxLevel; destruct (denoteLevel Syntax.Name names graph depth key) as [a|] eqn:E;
    [|discriminate].
  intro Read; inversion Read; subst u; rewrite tree_syntax_roundtrip; eapply denote_level_sound; exact E.
Qed.
Theorem succ_intern_syntax names graph p fuel name findName pushName pb sb state key u depth on values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> denoteSyntaxLevel names graph depth key=Some u ->
  WordBases (constructorSchema CSucc) pb sb ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value graph',values=[value] /\ LevelViewsExtend graph graph' /\
    LevelConstructed graph' /\ LevelObserved graph' (heap final) /\
    WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap final) (levelScratchOpen graph')
      (succRows (persistentLevels graph')) (succRows (scratchLevels graph')) /\
    denoteSyntaxLevel names graph' (Datatypes.S (treeDepth Syntax.Name (syntaxToTree u))) value=Some (Syntax.LSucc u) /\
    levelHasParam arenaTagTable (heap final) value=boolWord (syntaxHasParam u).
Proof.
  intros Built Obs Read Bases Store Find Push Lookup Run.
  destruct (succ_intern_invoke Syntax.Name names graph p fuel name findName pushName pb sb state key
    (syntaxToTree u) on values final Built Obs (syntax_input_denotes names graph depth key u Read)
    Bases Store Find Push Lookup Run) as [Locals [value [Values [graph' [Views [Built' [Obs' [Store' D]]]]]]]].
  split; [exact Locals|]; exists value,graph'; split; [exact Values|]; split; [exact Views|];
    split; [exact Built'|]; split; [exact Obs'|]; split; [exact Store'|]; split.
  - assert (Eval:denoteLevel Syntax.Name names graph' (Datatypes.S (treeDepth Syntax.Name (syntaxToTree u))) value=
      Some (TreeSucc (syntaxToTree u))).
    { apply denote_level_complete; [exact D|apply Nat.le_refl]. }
    unfold denoteSyntaxLevel; rewrite Eval.
    cbn [option_map treeToSyntax]; now rewrite syntax_tree_roundtrip.
  - assert (HP:syntaxHasParam u=treeHasParam Syntax.Name (syntaxToTree u)).
    { rewrite <-(syntax_tree_hasparam (syntaxToTree u)),syntax_tree_roundtrip; reflexivity. }
    rewrite HP.
    exact (constructed_level_hasparam Syntax.Name names graph' (heap final) value (TreeSucc (syntaxToTree u)) Built' Obs' D).
Qed.
Print Assumptions succ_intern_syntax.
End AguaLArenaSuccInternSyntax.
