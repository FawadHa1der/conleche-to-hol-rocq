(** Shared physical name/level state with structural graph invariants.
    This interface admits both scratch modes. The earlier NameLevelState
    carries LevelConstructed, whose empty/append history never opens scratch;
    it embeds here, but is not used as the general scratch-lifecycle model.
    Local row equations, child presence and column sizing are structural;
    the recursive semantic metadata conclusion is derived below. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemory
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaPool AguaLArenaPoolPrefix
 AguaLArenaNamePoolBounded AguaLArenaNameStores AguaLArenaLevelStores
 AguaLArenaNameLevelState AguaLArenaLevelGraph AguaLArenaLevelDenotation
 AguaLArenaLevelDenotationProof AguaLArenaLevelConstruction
 AguaLArenaLevelMetadataEquations AguaLArenaLevelMetadataPreservation
 AguaLArenaLevelMetadataSemantics AguaLArenaLevelPhysicalMetadata
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLArenaLevelSyntax
 AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaExtraConstructorFrame
 AguaLArenaExtraReadFrame AguaLFrontStringWriteFrame
 AguaLFrontStringNameFrame AguaLFrontStringLevelFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaPoolPrefix AguaLArenaNamePoolBounded
 AguaLArenaNameStores AguaLArenaLevelStores AguaLArenaNameLevelState
 AguaLArenaLevelGraph AguaLArenaLevelDenotation AguaLArenaLevelDenotationProof
 AguaLArenaLevelConstruction AguaLArenaLevelMetadataEquations
 AguaLArenaLevelMetadataPreservation AguaLArenaLevelMetadataSemantics
 AguaLArenaLevelPhysicalMetadata AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
 AguaLArenaLevelSyntax AguaLArenaStoreReadFrame AguaLArenaReadFrameStores
 AguaLArenaExtraConstructorFrame AguaLArenaExtraReadFrame AguaLFrontStringWriteFrame
 AguaLFrontStringNameFrame AguaLFrontStringLevelFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameLevelInvariant.

Record NameLevelInvariant names levels m : Prop := {
 invariant_names:NameStores names m;
 invariant_levels:LevelStores levels m;
 invariant_graph:LevelGraphInvariant levels
}.

Theorem constructed_state_invariant names levels m:
 NameLevelState names levels m -> NameLevelInvariant names levels m.
Proof. intros[N L C];constructor;[exact N|exact L|apply constructed_level_invariant;exact C]. Qed.

Theorem invariant_metadata names levels m:
 NameLevelInvariant names levels m -> MetadataEquations levels.
Proof. intros[_ _ [_ [_ Equations]]];exact Equations. Qed.

Theorem invariant_syntax_metadata names levels m fuel h level:
 NameLevelInvariant names levels m ->
 forall decodeNames,denoteSyntaxLevel decodeNames levels fuel h=Some level ->
 levelHasParam arenaTagTable m h=boolWord(syntaxHasParam level).
Proof.
 intros State decodeNames Read;unfold denoteSyntaxLevel in Read.
 destruct(denoteLevel Syntax.Name decodeNames levels fuel h)as[tree|]eqn:Tree;[|discriminate].
 cbn[option_map]in Read;injection Read as Value;subst level;rewrite syntax_tree_hasparam.
 pose proof(denote_level_sound Syntax.Name decodeNames levels fuel h tree Tree)as Denotes.
 destruct(level_denotes_view Syntax.Name decodeNames levels h tree Denotes)as[node[d View]].
 rewrite(graph_metadata_physical levels m h node d
  (level_stores_observed _ _ (invariant_levels _ _ _ State))View).
 exact(graph_hasparam_semantics Syntax.Name decodeNames levels h tree (invariant_metadata _ _ _ State)Denotes).
Qed.

Theorem string_invariant_frame names levels m final:
 StringWriteFrame m final -> PoolPrefixAgree m final(poolTop m) -> NamePoolBounded m ->
 NameLevelInvariant names levels m -> NameLevelInvariant names levels final.
Proof.
 intros Frame Prefix Bounds [Names Levels Graph];constructor.
 - eapply string_name_stores;eassumption.
 - eapply string_level_stores;eassumption.
 - exact Graph.
Qed.

Theorem universe_list_invariant_frame names levels m mf:
 ExtraConstructorFrame CLevels 58 m mf ->
 NameLevelInvariant names levels m -> NameLevelInvariant names levels mf.
Proof.
 intros Frame[Names[Zero[Succ[Max[IMax Param]]]]Graph].
 assert(Frames:forall c,c<>CLevels->StoreReadFrame(constructorSchema c)m mf).
 { intros c Different;apply extra_store_read_frame with(c:=CLevels)(col:=58%nat);
   [congruence|destruct c;discriminate|destruct c;discriminate|exact Frame]. }
 assert(Arrays:forall a,a<>58%nat->a<>39%nat->a<>40%nat->a<>1%nat->forall t,
  words mf(tierA a t)=words m(tierA a t)).
 { intros a C R S Ct t;apply(extra_arrays _ _ _ _ Frame);try assumption;intro E;apply(f_equal arr)in E;exact(Ct E). }
 constructor.
 - eapply name_stores_read_frame;[apply Frames;discriminate|apply Frames;discriminate|apply Frames;discriminate| | |exact Names].
   + exact(Arrays 0%nat ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)(W 0)).
   + exact(Arrays 0%nat ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)(W 1)).
 - split;[eapply read_framed_nullary_store;[apply Frames;discriminate|exact Zero]|].
   split;[eapply read_framed_word_column;[apply Frames;discriminate|intro t;apply Arrays;discriminate|exact Succ]|].
   split;[eapply read_framed_packed_column;[apply Frames;discriminate|intro t;apply Arrays;discriminate|exact Max]|].
   split;[eapply read_framed_packed_column;[apply Frames;discriminate|intro t;apply Arrays;discriminate|exact IMax]|].
   eapply read_framed_word_store;[apply Frames;discriminate|exact Param].
 - exact Graph.
Qed.

End AguaLArenaNameLevelInvariant.
Print Assumptions AguaLArenaNameLevelInvariant.constructed_state_invariant.
Print Assumptions AguaLArenaNameLevelInvariant.invariant_syntax_metadata.
Print Assumptions AguaLArenaNameLevelInvariant.string_invariant_frame.
Print Assumptions AguaLArenaNameLevelInvariant.universe_list_invariant_frame.
