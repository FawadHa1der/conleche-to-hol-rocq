(** Exact Syntax specialization after local metadata equations have been
    constructed through finite physical-reader/table-append sequences. *)
From ConLeche Require Import Syntax X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode
  AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction
  AguaLArenaLevelMetadataEquations AguaLArenaLevelSyntax.
Import X64Words AguaLArenaHandleTagTable AguaLArenaLevelColumnCode AguaLArenaLevelGraph
  AguaLArenaLevelDenotation AguaLArenaLevelPhysical AguaLArenaLevelConstruction
  AguaLArenaLevelMetadataEquations AguaLArenaLevelSyntax.
Unset Implicit Arguments.
Module AguaLArenaConstructedLevelSyntax.
Theorem constructed_syntax_level_metadata names graph m fuel h u :
  LevelConstructed graph -> LevelObserved graph m -> denoteSyntaxLevel names graph fuel h=Some u ->
  levelHasParam arenaTagTable m h=boolWord (syntaxHasParam u).
Proof.
  intros Built Obs Read; unfold denoteSyntaxLevel in Read.
  destruct (denoteLevel Syntax.Name names graph fuel h) as [t|] eqn:E; [|discriminate].
  inversion Read; subst; rewrite syntax_tree_hasparam.
  eapply constructed_evaluated_hasparam; eassumption.
Qed.
Print Assumptions constructed_syntax_level_metadata.
End AguaLArenaConstructedLevelSyntax.
