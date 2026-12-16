(** Transfer syntax readbacks through simultaneous extensions of the
    expression, list, level and name graphs. This handles changes of the
    level graph during installation and checking. The finite name and
    level budgets used for a successful read remain sufficient. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaL
  AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax AguaLArenaNameLevelInvariant
  AguaLArenaLevelDenotation AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelSyntax AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLArenaUniverseListSyntax AguaLArenaExprObservation AguaLArenaExprDenotation
  AguaLArenaExprBvarExtension AguaLArenaExprSyntax AguaLArenaExprMemoryReadback
  AguaLArenaExprReaderExtension AguaLArenaExprMeaningExtension AguaLArenaFullExprMemory
  AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable.
Import ListNotations X64Words AguaL
  AguaLArenaNameGraphExtension AguaLArenaNameMemorySyntax AguaLArenaNameLevelInvariant
  AguaLArenaLevelDenotation AguaLArenaLevelGraph AguaLArenaLevelGraphExtension
  AguaLArenaLevelSyntax AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical
  AguaLArenaUniverseListSyntax AguaLArenaExprObservation AguaLArenaExprDenotation
  AguaLArenaExprBvarExtension AguaLArenaExprSyntax AguaLArenaExprMemoryReadback
  AguaLArenaExprReaderExtension AguaLArenaExprMeaningExtension AguaLArenaFullExprMemory
  AguaLFrontDeclRowMeaning AguaLFrontFullMemoryExprTable.
Unset Implicit Arguments.
Module AguaLPendingReadbackGrowth.

Local Opaque levelView U W.

Theorem level_tree (names names' : word -> option Syntax.Name) before after :
  (forall h n, names h = Some n -> names' h = Some n) ->
  LevelViewsExtend before after ->
  forall fuel h tree, denoteLevel Syntax.Name names before fuel h = Some tree ->
    denoteLevel Syntax.Name names' after fuel h = Some tree.
Proof.
  intros Names Views fuel. induction fuel as [|fuel IH]; intros h tree Run; [discriminate|].
  cbn [denoteLevel] in Run |- *.
  destruct (levelView before h) as [[node d]|] eqn:View; [|discriminate].
  rewrite (Views _ _ _ View). destruct node as [|u|u v|u v|n].
  - exact Run.
  - destruct (denoteLevel Syntax.Name names before fuel u) as [a|] eqn:A; [|discriminate].
    rewrite (IH u a A). exact Run.
  - destruct (denoteLevel Syntax.Name names before fuel u) as [a|] eqn:A; [|discriminate].
    destruct (denoteLevel Syntax.Name names before fuel v) as [b|] eqn:B; [|discriminate].
    rewrite (IH u a A), (IH v b B). exact Run.
  - destruct (denoteLevel Syntax.Name names before fuel u) as [a|] eqn:A; [|discriminate].
    destruct (denoteLevel Syntax.Name names before fuel v) as [b|] eqn:B; [|discriminate].
    rewrite (IH u a A), (IH v b B). exact Run.
  - destruct (names n) as [value|] eqn:Read; [|discriminate].
    rewrite (Names n value Read). exact Run.
Qed.

Definition Extends levels m later t :=
  exists names names' lists lists' graph graph',
    NameLevelInvariant names levels m /\ NameLevelInvariant names' later t /\
    UniverseListsObserved lists m /\ UniverseListsObserved lists' t /\
    ExprObserved graph m /\ ExprObserved graph' t /\
    NameViewsExtend names names' /\ LevelViewsExtend levels later /\
    UniverseListViewsExtend lists lists' /\ ExprViewsExtend graph graph'.

Theorem expression levels m later t h e :
  Extends levels m later t ->
  FullExpressionReadback levels m h e -> FullExpressionReadback later t h e.
Proof.
  intros (names & names' & lists & lists' & graph & graph' & Old & New & Lists & Lists' &
    Graph & Graph' & NamesGrow & LevelsGrow & ListsGrow & GraphGrow)
    (nf & lf & ef & Read).
  pose proof (full_memory_expr_readback levels graph m nf lf ef h e Graph Read) as Meaning.
  assert (NameRead : forall x n, denoteMemorySyntaxName m nf x = Some n ->
      denoteMemorySyntaxName t nf x = Some n).
  { intros x n. exact (name_memory_syntax_extend _ _ _ _ nf x n
      (invariant_names _ _ _ Old) (invariant_names _ _ _ New) NamesGrow). }
  assert (LevelRead : forall x l,
      denoteSyntaxLevel (denoteMemorySyntaxName m nf) levels lf x = Some l ->
      denoteSyntaxLevel (denoteMemorySyntaxName t nf) later lf x = Some l).
  { intros x l. unfold denoteSyntaxLevel.
    destruct (denoteLevel Syntax.Name (denoteMemorySyntaxName m nf) levels lf x)
      as [tree|] eqn:Input; [|discriminate].
    rewrite (level_tree _ _ _ _ NameRead LevelsGrow _ _ _ Input). auto. }
  exists nf,lf,(exprDepth Syntax.Name Syntax.Level (syntaxToExpr e)).
  unfold denoteFullMemoryExpr. rewrite (expr_memory_readback _ _ _ _ _ graph' _ Graph').
  apply syntax_expr_complete; [|apply Nat.le_refl].
  unfold FullMemoryExprMeaning, FrontExprMeaning in Meaning.
  refine (expr_denotes_readers Syntax.Name Syntax.Level _ _ _ _ _ _ graph' h
    (syntaxToExpr e) NameRead LevelRead _ (expr_denotes_extend _ _ _ _ _ _ _ _ _ GraphGrow Meaning)).
  intros x us.
  rewrite (universe_list_syntax_readback lists levels m nf lf x Lists),
    (universe_list_syntax_readback lists' later t nf lf x Lists').
  exact (universe_list_syntax_extend _ _ _ _ _ _ ListsGrow LevelRead).
Qed.

Theorem observed levels m later t :
  Extends levels m later t ->
  exists names lists graph, NameLevelInvariant names later t /\
    UniverseListsObserved lists t /\ ExprObserved graph t.
Proof.
  intros (names & names' & lists & lists' & graph & graph' & _ & New & _ & Lists & _ & Graph & _).
  exists names',lists',graph'. exact (conj New (conj Lists Graph)).
Qed.
End AguaLPendingReadbackGrowth.
Print Assumptions AguaLPendingReadbackGrowth.expression.
