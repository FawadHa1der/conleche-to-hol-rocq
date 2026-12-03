(** The stored level flag follows from structural table representation,
    explicit leaf-column constraints and the established constructed graph.
    No stored-flag/semantic-readback equation is assumed.

    This is the hasParam projection of pinned LStore.derived_exact
    (ConRon/Arena/WFProofs.lean:574-628), using the existing finite graph
    construction proof and ArenaR's leaf-column constraints. It is not a port
    of full LStoreWF, a proof about the nested concrete NStore's denotation,
    or a theorem about the abstract hash component. *)
From Stdlib Require Import Bool.Bool.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle
 AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedLevelProjection AguaLArenaLevelGraph AguaLArenaLevelDenotation
 AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataEquations
 AguaLArenaLevelMetadataSemantics AguaLArenaLevelConstruction
 AguaLArenaLevelSyntax AguaLArenaNameMemorySyntax AguaLArenaNameLevelState.
Import X64Words AguaLArenaHandle AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLevelProjection
 AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
 AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataSemantics
 AguaLArenaLevelConstruction AguaLArenaLevelSyntax
 AguaLArenaNameMemorySyntax AguaLArenaNameLevelState.
Unset Implicit Arguments.
Module AguaLArenaTypedLevelFlag.

Lemma bool_word_injective a b : boolWord a=boolWord b -> a=b.
Proof.
 intro Equal;pose proof(f_equal(@fst bool(bits 63))Equal)as Leading.
 destruct a,b;exact Leading.
Qed.

(* Unlike the historical LevelConstructed premise, the structural local
   equations do not require a closed scratch tier. *)
Theorem typed_level_denotation_flag_equations N names st w tree :
 LevelLeafFlags st -> MetadataEquations(lStoreGraph st) ->
 LevelDenotes N names(lStoreGraph st)w tree ->
 levelHasParameter(lStoreDerived st(@decode LevelKind w))=treeHasParam N tree.
Proof.
 Local Opaque U W.
 intros Leaves Equations Denotes.
 idtac "FLAG_VIEW_START".
 destruct(level_denotes_view N names(lStoreGraph st)w tree Denotes)as[node[d View]].
 idtac "FLAG_STORED_START".
 pose proof(l_store_view_metadata st w node d Leaves View)as Stored.
 idtac "FLAG_SEMANTIC_START".
 pose proof(graph_hasparam_semantics N names(lStoreGraph st)w tree Equations Denotes)as Semantic.
 idtac "FLAG_REWRITE_START".
 unfold graphHasParam in Semantic;rewrite View in Semantic;rewrite Stored in Semantic.
 idtac "FLAG_INJECT_START".
 apply bool_word_injective;exact Semantic.
Qed.

Theorem typed_level_syntax_flag_equations names st fuel w level :
 LevelLeafFlags st -> MetadataEquations(lStoreGraph st) ->
 denoteSyntaxLevel names(lStoreGraph st)fuel w=Some level ->
 levelHasParameter(lStoreDerived st(@decode LevelKind w))=syntaxHasParam level.
Proof.
 idtac "FLAG_SYNTAX_START".
 intros Leaves Equations Read;unfold denoteSyntaxLevel in Read.
 destruct(denoteLevel Syntax.Name names(lStoreGraph st)fuel w)as[tree|]eqn:Tree;[|discriminate].
 cbn[option_map]in Read;injection Read as Level;subst level.
 rewrite syntax_tree_hasparam.
 apply(typed_level_denotation_flag_equations Syntax.Name names st w tree Leaves Equations).
 exact(denote_level_sound Syntax.Name names(lStoreGraph st)fuel w tree Tree).
Qed.

Theorem typed_level_denotation_flag N names st w tree :
 LevelLeafFlags st -> LevelConstructed(lStoreGraph st) ->
 LevelDenotes N names(lStoreGraph st)w tree ->
 levelHasParameter(lStoreDerived st(@decode LevelKind w))=treeHasParam N tree.
Proof.
 intros Leaves Built Denotes.
 destruct(level_denotes_view N names(lStoreGraph st)w tree Denotes)as[node[d View]].
 pose proof(l_store_view_metadata st w node d Leaves View)as Stored.
 destruct(constructed_level_invariant(lStoreGraph st)Built)as[Sized[Closed Equations]].
 pose proof(graph_hasparam_semantics N names(lStoreGraph st)w tree Equations Denotes)as Semantic.
 unfold graphHasParam in Semantic;rewrite View in Semantic;rewrite Stored in Semantic.
 apply bool_word_injective;exact Semantic.
Qed.

Theorem typed_level_syntax_flag names st fuel w level :
 LevelLeafFlags st -> LevelConstructed(lStoreGraph st) ->
 denoteSyntaxLevel names(lStoreGraph st)fuel w=Some level ->
 levelHasParameter(lStoreDerived st(@decode LevelKind w))=syntaxHasParam level.
Proof.
 intros Leaves Built Read;unfold denoteSyntaxLevel in Read.
 destruct(denoteLevel Syntax.Name names(lStoreGraph st)fuel w)as[tree|]eqn:Tree;[|discriminate].
 cbn[option_map]in Read;injection Read as Level;subst level.
 rewrite syntax_tree_hasparam.
 apply(typed_level_denotation_flag Syntax.Name names st w tree Leaves Built).
 exact(denote_level_sound Syntax.Name names(lStoreGraph st)fuel w tree Tree).
Qed.

(** Directly discharges AguaLStrLs1ArenaOperation.loaded's LevelFlag premise.
    The graph equality is a concrete five-table representation condition.
    The other extra premise is ConstT2 on the two stored leaf columns. *)
Theorem typed_level_state_flag names levels st m nameFuel levelFuel w level :
 NameLevelState names levels m -> levels=lStoreGraph st -> LevelLeafFlags st ->
 denoteSyntaxLevel(denoteMemorySyntaxName m nameFuel)levels levelFuel w=Some level ->
 levelHasParameter(lStoreDerived st(@decode LevelKind w))=syntaxHasParam level.
Proof.
 intros State Projection Leaves Read;subst levels.
 exact(typed_level_syntax_flag(denoteMemorySyntaxName m nameFuel)st levelFuel w level
  Leaves(state_constructed _ _ _ State)Read).
Qed.

End AguaLArenaTypedLevelFlag.
Print Assumptions AguaLArenaTypedLevelFlag.typed_level_denotation_flag.
Print Assumptions AguaLArenaTypedLevelFlag.typed_level_syntax_flag.
Print Assumptions AguaLArenaTypedLevelFlag.typed_level_state_flag.
Print Assumptions AguaLArenaTypedLevelFlag.typed_level_denotation_flag_equations.
Print Assumptions AguaLArenaTypedLevelFlag.typed_level_syntax_flag_equations.
