(** Separate specialization of the independent arena graph to the checker's
    exact Syntax.Name and Syntax.Level types. This module is audited with
    the canonical Syntax objects, outside the standalone x64 closure. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaLArenaHandleTagTable
  AguaLArenaLevelColumnCode AguaLArenaLevelGraph AguaLArenaLevelDenotation
  AguaLArenaLevelPhysical AguaLArenaLevelLocalRows AguaLArenaLevelMetadataEquations
  AguaLArenaLevelMetadataSemantics.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph
  AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelLocalRows
  AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataSemantics.
Unset Implicit Arguments.
Module AguaLArenaLevelSyntax.
Fixpoint treeToSyntax (t:levelTree Syntax.Name) : Syntax.Level := match t with
| TreeZero=>Syntax.LZero | TreeSucc a=>Syntax.LSucc (treeToSyntax a)
| TreeMax a b=>Syntax.LMax (treeToSyntax a) (treeToSyntax b)
| TreeIMax a b=>Syntax.LIMax (treeToSyntax a) (treeToSyntax b)
| TreeParam n=>Syntax.LParam n end.
Fixpoint syntaxToTree (u:Syntax.Level) : levelTree Syntax.Name := match u with
| Syntax.LZero=>TreeZero | Syntax.LSucc a=>TreeSucc (syntaxToTree a)
| Syntax.LMax a b=>TreeMax (syntaxToTree a) (syntaxToTree b)
| Syntax.LIMax a b=>TreeIMax (syntaxToTree a) (syntaxToTree b)
| Syntax.LParam n=>TreeParam n end.
Fixpoint syntaxHasParam (u:Syntax.Level) : bool := match u with
| Syntax.LZero=>false | Syntax.LSucc a=>syntaxHasParam a
| Syntax.LMax a b | Syntax.LIMax a b=>syntaxHasParam a || syntaxHasParam b
| Syntax.LParam _=>true end.
Definition denoteSyntaxLevel (names:word->option Syntax.Name) graph fuel h :=
  option_map treeToSyntax (denoteLevel Syntax.Name names graph fuel h).
Theorem syntax_tree_roundtrip u : treeToSyntax (syntaxToTree u)=u.
Proof. induction u; cbn; congruence. Qed.
Theorem tree_syntax_roundtrip t : syntaxToTree (treeToSyntax t)=t.
Proof. induction t; cbn; congruence. Qed.
Theorem syntax_tree_hasparam t : syntaxHasParam (treeToSyntax t)=treeHasParam Syntax.Name t.
Proof. induction t; cbn; congruence. Qed.
Theorem syntax_level_metadata names graph m fuel h u :
  LevelObserved graph m ->
  LocalLevelRows graph (persistentLevels graph) -> LocalLevelRows graph (scratchLevels graph) ->
  denoteSyntaxLevel names graph fuel h=Some u ->
  levelHasParam arenaTagTable m h=boolWord (syntaxHasParam u).
Proof.
  intros Obs P S Read; unfold denoteSyntaxLevel in Read.
  destruct (denoteLevel Syntax.Name names graph fuel h) as [t|] eqn:E; [|discriminate].
  inversion Read; subst; rewrite syntax_tree_hasparam.
  eapply evaluated_level_hasparam; eassumption.
Qed.
Print Assumptions syntax_level_metadata.
End AguaLArenaLevelSyntax.
