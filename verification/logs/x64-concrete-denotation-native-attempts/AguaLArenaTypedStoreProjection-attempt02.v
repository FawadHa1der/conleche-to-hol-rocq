(** Composition of the concrete NStore/LStore/LsStore representations.
    The full five-table level projection supplies the node-only relation;
    it does not need any assumed semantic readback or stored leaf flags.
    Name reads use the actual nested NStore at its own nodeCount+1.

    The list projection retains all node/derived/cons fields through the
    existing lsTableWords. Exact option-valued views include absent, invalid
    and wide handles. Physical list views are connected only through actual
    UniverseListsObserved or UniverseListColumns evidence, never by assuming
    that an arbitrary cons hit identifies a stored node.

    This is not full NStoreWF/LStoreWF/LsStoreWF. Numeric representability,
    source String validity, abstract hash realization, native execution and
    live-handle totality remain separate obligations. The memory level reader
    reads names from the physical heap and level nodes from the explicit graph. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaTable
 AguaLArenaTableMap AguaLArenaUniverseListKeys AguaLArenaUniverseListTables
 AguaLArenaTypedNameLevelStore AguaLArenaTypedLsStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelFlag
 AguaLArenaNameSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaLevelGraph AguaLArenaLevelSyntax AguaLArenaLevelMetadataEquations
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaTableMap
 AguaLArenaUniverseListKeys AguaLArenaUniverseListTables AguaLArenaTypedNameLevelStore
 AguaLArenaTypedLsStore AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
 AguaLArenaTypedLevelProjection AguaLArenaTypedLevelDenotation AguaLArenaTypedLevelFlag
 AguaLArenaNameSyntax AguaLArenaNameStores AguaLArenaNameMemorySyntax
 AguaLArenaLevelGraph AguaLArenaLevelSyntax AguaLArenaLevelMetadataEquations
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListReadback
 AguaLArenaUniverseListRelation AguaLArenaUniverseListColumnStore.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTypedStoreProjection.

Theorem l_tables_nodes_projection tb : LevelTableNodesProjection tb(lTablesWords tb).
Proof. idtac "STORE_PROJECTION_PROOF_1".
 unfold LevelTableNodesProjection,lTablesWords,levelTableWords,tableMap.
 cbn[zeroRows succRows maxRows imaxRows paramRows nodes].
 rewrite map_id;repeat split;reflexivity.
Qed.

Theorem l_store_nodes_projection st : LevelNodesProjection st(lStoreGraph st).
Proof. idtac "STORE_PROJECTION_PROOF_2".
 split;[reflexivity|split;apply l_tables_nodes_projection].
Qed.

Theorem l_store_nodes_projection_count st : levelGraphNodeCount(lStoreGraph st)=lNodeCount st.
Proof. idtac "STORE_PROJECTION_PROOF_3". apply level_nodes_count;apply l_store_nodes_projection. Qed.

Definition canonicalNameFuel (st:LStore) : nat := Datatypes.S(nNodeCount(lNames st)).
Definition canonicalLevelFuel (st:LStore) : nat := Datatypes.S(lNodeCount st).
Definition canonicalLevelReader (st:LStore) : word->option Syntax.Level :=
 denoteSyntaxLevel(denoteSyntaxName(nStoreGraph(lNames st))(canonicalNameFuel st))
  (lStoreGraph st)(canonicalLevelFuel st).
Definition canonicalMemoryLevelReader (st:LStore) m : word->option Syntax.Level :=
 denoteSyntaxLevel(denoteMemorySyntaxName m(canonicalNameFuel st))
  (lStoreGraph st)(canonicalLevelFuel st).

Theorem l_store_denote_aux_projection st fuel h : NStoreNumbersFit(lNames st) ->
 denoteSyntaxLevel(denoteSyntaxName(nStoreGraph(lNames st))(canonicalNameFuel st))
  (lStoreGraph st)fuel(encode h)=lDenoteAux st fuel h.
Proof. idtac "STORE_PROJECTION_PROOF_4".
 intro Fits;apply l_denote_aux_projection;[apply l_store_nodes_projection|exact Fits].
Qed.

Theorem l_store_denote_projection st h : NStoreNumbersFit(lNames st) ->
 canonicalLevelReader st(encode h)=lDenote st h.
Proof. idtac "STORE_PROJECTION_PROOF_5".
 intro Fits;unfold canonicalLevelReader;apply l_denote_projection;
 [apply l_store_nodes_projection|exact Fits].
Qed.

Theorem l_store_denote_projection_word st w :
 NStoreNumbersFit(lNames st) -> U w<hmodulus ->
 canonicalLevelReader st w=lDenote st(@decode LevelKind w).
Proof. idtac "STORE_PROJECTION_PROOF_6".
 intros Fits Fit;rewrite <-(encode_decode LevelKind w Fit)at 1.
 apply l_store_denote_projection;exact Fits.
Qed.

Theorem l_store_denote_aux_memory st m fuel h :
 NStoreNumbersFit(lNames st) -> NameStores(nStoreGraph(lNames st))m ->
 denoteSyntaxLevel(denoteMemorySyntaxName m(canonicalNameFuel st))
  (lStoreGraph st)fuel(encode h)=lDenoteAux st fuel h.
Proof. idtac "STORE_PROJECTION_PROOF_7".
 intros Fits Names;apply l_denote_aux_memory;
 [apply l_store_nodes_projection|exact Fits|exact Names].
Qed.

Theorem l_store_denote_memory st m h :
 NStoreNumbersFit(lNames st) -> NameStores(nStoreGraph(lNames st))m ->
 canonicalMemoryLevelReader st m(encode h)=lDenote st h.
Proof. idtac "STORE_PROJECTION_PROOF_8".
 intros Fits Names;unfold canonicalMemoryLevelReader;apply l_denote_memory;
 [apply l_store_nodes_projection|exact Fits|exact Names].
Qed.

Theorem l_store_denote_memory_word st m w :
 NStoreNumbersFit(lNames st) -> NameStores(nStoreGraph(lNames st))m -> U w<hmodulus ->
 canonicalMemoryLevelReader st m w=lDenote st(@decode LevelKind w).
Proof. idtac "STORE_PROJECTION_PROOF_9".
 intros Fits Names Fit;rewrite <-(encode_decode LevelKind w Fit)at 1.
 apply l_store_denote_memory;assumption.
Qed.

(** This flag theorem starts with concrete canonical denotation. Its stored
    flag conclusion is derived from actual leaf-column constraints and local
    metadata equations; it is not introduced as a readback premise. *)
Theorem l_store_denote_flag st h level :
 NStoreNumbersFit(lNames st) -> LevelLeafFlags st -> MetadataEquations(lStoreGraph st) ->
 lDenote st h=Some level ->
 levelHasParameter(lStoreDerived st h)=syntaxHasParam level.
Proof. idtac "STORE_PROJECTION_PROOF_10".
 intros Fits Leaves Equations Read.
 assert(Graph:canonicalLevelReader st(encode h)=Some level).
 { rewrite(l_store_denote_projection st h Fits);exact Read. }
 pose proof(typed_level_syntax_flag_equations
  (denoteSyntaxName(nStoreGraph(lNames st))(canonicalNameFuel st))st(canonicalLevelFuel st)
  (encode h)level Leaves Equations Graph)as Flag.
 rewrite decode_encode in Flag;exact Flag.
Qed.

Definition lsStoreGraph (st:LsStore) : universeListGraph :=
 UniverseListGraph(lsTableWords(lsPers st))(lsTableWords(lsScr st))(lsScratchOn st).

Theorem ls_store_graph_empty : lsStoreGraph lsStoreEmpty=emptyUniverseListGraph.
Proof. idtac "STORE_PROJECTION_PROOF_11". reflexivity. Qed.
Theorem ls_store_graph_enable st : lsStoreGraph(lsEnableScratch st)=
 UniverseListGraph(lsTableWords(lsPers st))(lsTableWords lsTablesEmpty)true.
Proof. idtac "STORE_PROJECTION_PROOF_12". reflexivity. Qed.
Theorem ls_store_graph_drop st : lsStoreGraph(lsDropScratch st)=
 UniverseListGraph(lsTableWords(lsPers st))(lsTableWords lsTablesEmpty)false.
Proof. idtac "STORE_PROJECTION_PROOF_13". reflexivity. Qed.

Lemma ls_table_wide_absent tb h : isWide h=true -> lsTableGet tb h=None.
Proof. idtac "STORE_PROJECTION_PROOF_14".
 intro Wide;assert(Tag:tag h=4)by(unfold tag;rewrite Wide;reflexivity).
 unfold lsTableGet;rewrite Tag;reflexivity.
Qed.

Lemma ls_table_node_view_projection tb h :
 (if isWide h then None else if tag h=?0 then
   nth_error(nodes(lsTableWords tb))(Z.to_nat(index h))else None)=
 option_map lsWords(lsTableGet tb h).
Proof. idtac "STORE_PROJECTION_PROOF_15".
 destruct(isWide h)eqn:Wide.
 - rewrite(ls_table_wide_absent tb h Wide);reflexivity.
 - unfold lsTableGet;destruct(tag h=?0);[apply ls_table_words_node|reflexivity].
Qed.

Theorem ls_store_view_projection st w : U w<hmodulus ->
 universeListView(lsStoreGraph st)w=
 option_map lsWords(lsStoreView st(@decode LevelsKind w)).
Proof. idtac "STORE_PROJECTION_PROOF_16".
 intro Fit;unfold universeListView;rewrite(proj2(Z.ltb_lt _ _)Fit).
 unfold universeListRowsAt,lsStoreGraph,lsStoreView,persistent.
 cbn[persistentUniverseLists scratchUniverseLists universeListsOpen].
 destruct(tier(@decode LevelsKind w)=?0);cbn[orb].
 - apply ls_table_node_view_projection.
 - destruct(lsScratchOn st);[apply ls_table_node_view_projection|reflexivity].
Qed.

Theorem ls_store_encoded_view st h :
 universeListView(lsStoreGraph st)(encode h)=option_map lsWords(lsStoreView st h).
Proof. idtac "STORE_PROJECTION_PROOF_17".
 rewrite(ls_store_view_projection st(encode h)(encoded_handle_fit LevelsKind h)),decode_encode.
 reflexivity.
Qed.

Theorem ls_store_columns_observed st m :
 UniverseListColumns m(lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st)) ->
 UniverseListsObserved(lsStoreGraph st)m.
Proof. idtac "STORE_PROJECTION_PROOF_18".
 intros[Store Columns];apply universe_list_store_observed;exact Store.
Qed.

Theorem ls_store_observed_view st m w :
 UniverseListsObserved(lsStoreGraph st)m -> U w<hmodulus ->
 physicalUniverseListView m w=option_map lsWords(lsStoreView st(@decode LevelsKind w)).
Proof. idtac "STORE_PROJECTION_PROOF_19".
 intros Observed Fit;rewrite(universe_list_view_readback(lsStoreGraph st)m w Observed).
 apply ls_store_view_projection;exact Fit.
Qed.

Theorem ls_store_columns_view st m w :
 UniverseListColumns m(lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st)) ->
 U w<hmodulus ->
 physicalUniverseListView m w=option_map lsWords(lsStoreView st(@decode LevelsKind w)).
Proof. idtac "STORE_PROJECTION_PROOF_20".
 intros Columns Fit;apply ls_store_observed_view;
 [apply ls_store_columns_observed;exact Columns|exact Fit].
Qed.

Theorem ls_store_observed_encoded_view st m h :
 UniverseListsObserved(lsStoreGraph st)m ->
 physicalUniverseListView m(encode h)=option_map lsWords(lsStoreView st h).
Proof. idtac "STORE_PROJECTION_PROOF_21".
 intro Observed;rewrite(ls_store_observed_view st m(encode h)Observed(encoded_handle_fit LevelsKind h)),
  decode_encode;reflexivity.
Qed.

Theorem ls_store_columns_encoded_view st m h :
 UniverseListColumns m(lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st)) ->
 physicalUniverseListView m(encode h)=option_map lsWords(lsStoreView st h).
Proof. idtac "STORE_PROJECTION_PROOF_22".
 intro Columns;apply ls_store_observed_encoded_view;apply ls_store_columns_observed;exact Columns.
Qed.

Theorem ls_store_columns_view_some st m h key :
 UniverseListColumns m(lsScratchOn st)(lsTableWords(lsPers st))(lsTableWords(lsScr st)) ->
 (physicalUniverseListView m(encode h)=Some(lsWords key) <-> lsStoreView st h=Some key).
Proof. idtac "STORE_PROJECTION_PROOF_23".
 intro Columns;rewrite(ls_store_columns_encoded_view st m h Columns).
 destruct(lsStoreView st h)as[us|];cbn[option_map];split;intro View;try discriminate.
 - injection View as Words;apply ls_words_injective in Words;subst us;reflexivity.
 - injection View as Same;subst us;reflexivity.
Qed.

End AguaLArenaTypedStoreProjection.
Print Assumptions AguaLArenaTypedStoreProjection.l_store_nodes_projection.
Print Assumptions AguaLArenaTypedStoreProjection.l_store_denote_memory.
Print Assumptions AguaLArenaTypedStoreProjection.l_store_denote_flag.
Print Assumptions AguaLArenaTypedStoreProjection.ls_store_encoded_view.
Print Assumptions AguaLArenaTypedStoreProjection.ls_store_columns_view_some.
