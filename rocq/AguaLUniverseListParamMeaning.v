(** The physical list metadata scan agrees with semantic hasParam after
    successful level-list readback. The result is derived from constructed
    level metadata, including the actual pinned source tag table. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL
 AguaLArenaHandleTagTable AguaLArenaNameMemorySyntax AguaLArenaNameLevelState
 AguaLArenaLevelColumnCode AguaLArenaLevelConstruction AguaLArenaLevelPhysical
 AguaLArenaLevelStores AguaLArenaLevelSyntax AguaLArenaConstructedLevelSyntax
 AguaLArenaLevelMetadataEquations AguaLArenaPoolReadback AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListReadModel AguaCheckerSourceData AguaCheckerLevelGraph.
Import ListNotations X64Words X64CompilerBin AguaL
 AguaLArenaHandleTagTable AguaLArenaNameMemorySyntax AguaLArenaNameLevelState
 AguaLArenaLevelColumnCode AguaLArenaLevelConstruction AguaLArenaLevelPhysical
 AguaLArenaLevelStores AguaLArenaLevelSyntax AguaLArenaConstructedLevelSyntax
 AguaLArenaLevelMetadataEquations AguaLArenaPoolReadback AguaLArenaUniverseListSyntax
 AguaLArenaUniverseListReadModel.
Unset Implicit Arguments.
Module AguaLUniverseListParamMeaning.

Definition listSyntaxHasParam (values:list Syntax.Level):bool := existsb syntaxHasParam values.

Lemma fold_meaning names graph m fuel words values:
 LevelConstructed graph->LevelObserved graph m->
 Forall2(fun h value=>denoteSyntaxLevel names graph fuel h=Some value)words values->
 forall accumulator,
 fold_left(fun acc h=>evalBin BOr acc(levelHasParam arenaTagTable m h))words(boolWord accumulator)=
 boolWord(accumulator ||listSyntaxHasParam values).
Proof.
 intros Built Observed Read;induction Read as[|h value words values Head Tail IH];intro accumulator.
 - cbn[fold_left listSyntaxHasParam existsb];destruct accumulator;reflexivity.
 - cbn[fold_left].
   rewrite(constructed_syntax_level_metadata names graph m fuel h value Built Observed Head),bool_word_or,IH.
   unfold listSyntaxHasParam;cbn[existsb].
   destruct accumulator, (syntaxHasParam value), (existsb syntaxHasParam values);reflexivity.
Qed.

Theorem read_meaning names graph m fuel words values:
 LevelConstructed graph->LevelObserved graph m->
 readUniverseHandles(denoteSyntaxLevel names graph fuel)words=Some values->
 fold_left(fun acc h=>evalBin BOr acc(levelHasParam arenaTagTable m h))words(boolWord false)=
 boolWord(listSyntaxHasParam values).
Proof.
 intros Built Observed Read;apply read_universe_handles_spec in Read.
 exact(fold_meaning names graph m fuel words values Built Observed Read false).
Qed.

Theorem source_pool names levels m nameFuel levelFuel offset length values:
 NameLevelState names levels m->
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel)
  (poolWords m offset length)=Some values->
 universeListParam AguaCheckerSourceData0000 m offset length=boolWord(listSyntaxHasParam values).
Proof.
 intros State Read;rewrite universe_list_param_words,checker_arena_tag_table_exact.
 exact(read_meaning (denoteMemorySyntaxName m nameFuel)levels m levelFuel(poolWords m offset length)values
  (state_constructed _ _ _ State)(level_stores_observed _ _ (state_levels _ _ _ State))Read).
Qed.
End AguaLUniverseListParamMeaning.
Print Assumptions AguaLUniverseListParamMeaning.fold_meaning.
Print Assumptions AguaLUniverseListParamMeaning.read_meaning.
Print Assumptions AguaLUniverseListParamMeaning.source_pool.
