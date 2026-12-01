(** Replacing only the input byte array leaves the complete physical
    frontend graphs, declaration rows and resource meanings unchanged. *)
From ConLeche Require Import X64Words AguaLInputView AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLArenaNamePhysical AguaLArenaNameStores
 AguaLArenaNameLevelState AguaLArenaExprObservation AguaLFrontBasicExprStores AguaLFrontTripleExprStores
 AguaLArenaLiteralGraphStore AguaLFrontEightSourceState AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaSchemas AguaLMetadataTripleReadFrame AguaLArenaSortStoreFrames AguaLArenaLevelStores AguaLInputPhysicalReadback AguaLFrontLiteralReadFrame AguaLArenaUniverseListColumnStore AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListPhysical AguaLArenaColumnStore AguaLFrontConstantPrefixFrame AguaLFrontFullMemoryExprTable AguaLFrontExprTable AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelMeaning AguaLFrontLevelTable AguaLFrontDecodedIds AguaLFrontDeclRowMeaning AguaLFrontFullDeclarationFrame AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension AguaLFrontSourceIds AguaLFrontTableFrame.
Import X64Words AguaLInputView AguaLFrontTenSourceState AguaLFrontParamPutRoom
 AguaLFrontFullDeclarationArena AguaLFrontInductiveWorkCode AguaLArenaNamePhysical AguaLArenaNameStores
 AguaLArenaNameLevelState AguaLArenaExprObservation AguaLFrontBasicExprStores AguaLFrontTripleExprStores
 AguaLArenaLiteralGraphStore AguaLFrontEightSourceState AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaSchemas AguaLMetadataTripleReadFrame AguaLArenaSortStoreFrames AguaLArenaLevelStores AguaLInputPhysicalReadback AguaLFrontLiteralReadFrame AguaLArenaUniverseListColumnStore AguaLArenaUniverseListRecord AguaLArenaUniverseListRelation AguaLArenaUniverseListPhysical AguaLArenaColumnStore AguaLFrontConstantPrefixFrame AguaLFrontFullMemoryExprTable AguaLFrontExprTable AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontLevelMeaning AguaLFrontLevelTable AguaLFrontDecodedIds AguaLFrontDeclRowMeaning AguaLFrontFullDeclarationFrame AguaLArenaExprMeaningExtension AguaLArenaExprReaderExtension AguaLFrontSourceIds AguaLFrontTableFrame.
Unset Implicit Arguments.
Module AguaLInputFrontendFrame.
Local Opaque U W.
Lemma input_store_read input data schema m:
 StoreReadFrame schema m(inputMemory input data m)/\StoreReadFrame schema(inputMemory input data m)m.
Proof. split;constructor;intros;try reflexivity;split;reflexivity. Qed.
Lemma input_name_tier input data rows m tier:
 NameTierObserved rows(inputMemory input data m)tier<->NameTierObserved rows m tier.
Proof. split;intros[A B C D E];constructor;assumption. Qed.
Lemma input_name_observed input data graph m:
 NameObserved graph(inputMemory input data m)<->NameObserved graph m.
Proof.
 split;intros[Flag[P S]];split;[exact Flag| |exact Flag|];split.
 - exact(proj1(input_name_tier input data _ m _)P).
 - exact(proj1(input_name_tier input data _ m _)S).
 - exact(proj2(input_name_tier input data _ m _)P).
 - exact(proj2(input_name_tier input data _ m _)S).
Qed.
Lemma input_name_stores input data graph m:
 NameStores graph(inputMemory input data m)<->NameStores graph m.
Proof.
 split;intro Store.
 - apply(name_stores_read_frame graph(inputMemory input data m)m);try reflexivity;try exact Store;
   exact(proj2(input_store_read input data _ m)).
 - apply(name_stores_read_frame graph m(inputMemory input data m));try reflexivity;try exact Store;
   exact(proj1(input_store_read input data _ m)).
Qed.
Lemma input_level_stores input data graph m:
 LevelStores graph(inputMemory input data m)<->LevelStores graph m.
Proof.
 split;intro Store.
 - apply(level_stores_read_frame graph(inputMemory input data m)m);try(intro t;reflexivity);try exact Store;
   intro c;exact(proj2(input_store_read input data _ m)).
 - apply(level_stores_read_frame graph m(inputMemory input data m));try(intro t;reflexivity);try exact Store;
   intro c;exact(proj1(input_store_read input data _ m)).
Qed.
Lemma input_name_level input data names levels m:
 NameLevelState names levels(inputMemory input data m)<->NameLevelState names levels m.
Proof.
 split;intros[Names Levels Built];constructor;try exact Built.
 - exact(proj1(input_name_stores input data names m)Names).
 - exact(proj1(input_level_stores input data levels m)Levels).
 - exact(proj2(input_name_stores input data names m)Names).
 - exact(proj2(input_level_stores input data levels m)Levels).
Qed.
Lemma input_expr_tier input data rows m tier:
 ExprTierObserved rows(inputMemory input data m)tier<->ExprTierObserved rows m tier.
Proof. split;intros[A B C D E F G H I J];constructor;assumption. Qed.
Lemma input_expr_observed input data graph m:
 ExprObserved graph(inputMemory input data m)<->ExprObserved graph m.
Proof.
 split;intros[Flag[P S]];split;[exact Flag| |exact Flag|];split.
 - exact(proj1(input_expr_tier input data _ m _)P).
 - exact(proj1(input_expr_tier input data _ m _)S).
 - exact(proj2(input_expr_tier input data _ m _)P).
 - exact(proj2(input_expr_tier input data _ m _)S).
Qed.
Lemma input_basic_stores input data graph m:
 BasicExprStores graph(inputMemory input data m)<->BasicExprStores graph m.
Proof.
 split;intros[Bvars Sorts Packed];constructor.
 - unfold BvarExprStore in *;eapply read_framed_word_store;[exact(proj2(input_store_read input data _ m))|exact Bvars].
 - unfold SortStore in *;eapply read_framed_word_column;[exact(proj2(input_store_read input data _ m))|intro t;reflexivity|exact Sorts].
 - intro kind;unfold PackedExprStore in *;eapply read_framed_packed_store;[exact(proj2(input_store_read input data _ m))|exact(Packed kind)].
 - unfold BvarExprStore in *;eapply read_framed_word_store;[exact(proj1(input_store_read input data _ m))|exact Bvars].
 - unfold SortStore in *;eapply read_framed_word_column;[exact(proj1(input_store_read input data _ m))|intro t;reflexivity|exact Sorts].
 - intro kind;unfold PackedExprStore in *;eapply read_framed_packed_store;[exact(proj1(input_store_read input data _ m))|exact(Packed kind)].
Qed.
Lemma input_triple_stores input data graph m:
 TripleExprStores graph(inputMemory input data m)<->TripleExprStores graph m.
Proof.
 split;intros[Basic Triples];constructor.
 - exact(proj1(input_basic_stores input data graph m)Basic).
 - intro kind;unfold TripleExprStore in *;eapply read_framed_triple_store;[exact(proj2(input_store_read input data _ m))|exact(Triples kind)].
 - exact(proj2(input_basic_stores input data graph m)Basic).
 - intro kind;unfold TripleExprStore in *;eapply read_framed_triple_store;[exact(proj1(input_store_read input data _ m))|exact(Triples kind)].
Qed.
Lemma input_literal_graph input data graph m persistent scratch:
 LiteralGraphStore graph(inputMemory input data m)persistent scratch<->LiteralGraphStore graph m persistent scratch.
Proof.
 split;intros[A B C D E];constructor;try assumption.
 - eapply literal_read_frame_store;[exact(proj2(input_store_read input data _ m))|intros;rewrite input_pool_words;reflexivity|exact A].
 - eapply literal_read_frame_store;[exact(proj1(input_store_read input data _ m))|intros;rewrite input_pool_words;reflexivity|exact A].
Qed.
Lemma input_universe_columns input data m on persistent scratch:
 UniverseListColumns(inputMemory input data m)on persistent scratch<->UniverseListColumns m on persistent scratch.
Proof.
 split;intros[Store[P S]];split.
 - eapply read_framed_store;[exact(proj2(input_store_read input data _ m))| | | |exact Store].
   + intros t i key;unfold UniverseListConsRecord,universeListRecord;rewrite input_pool_words,input_field;exact(fun H=>H).
   + intros t i;unfold universeListStoredHash;reflexivity.
   + intros t i key;unfold universeListStoredHash;exact(fun H=>H).
 - split;exact P||exact S.
 - eapply read_framed_store;[exact(proj1(input_store_read input data _ m))| | | |exact Store].
   + intros t i key;unfold UniverseListConsRecord,universeListRecord;rewrite input_pool_words,input_field;exact(fun H=>H).
   + intros t i;unfold universeListStoredHash;reflexivity.
   + intros t i key;unfold universeListStoredHash;exact(fun H=>H).
 - split;exact P||exact S.
Qed.
Lemma input_constant_store input data graph m:
 ConstExprStore graph(inputMemory input data m)<->ConstExprStore graph m.
Proof.
 split;intro Store;unfold ConstExprStore in *.
 - eapply read_framed_packed_column;[exact(proj2(input_store_read input data _ m))|intro t;reflexivity|exact Store].
 - eapply read_framed_packed_column;[exact(proj1(input_store_read input data _ m))|intro t;reflexivity|exact Store].
Qed.
Lemma input_expr_meaning input data levels graph m nf lf h value:
 FullMemoryExprMeaning levels graph(inputMemory input data m)nf lf h value<->FullMemoryExprMeaning levels graph m nf lf h value.
Proof.
 unfold FullMemoryExprMeaning,FrontExprMeaning;rewrite input_syntax_name;split;intro Meaning.
 - eapply expr_denotes_readers;[| | |exact Meaning].
   + intros;assumption.
   + intros;assumption.
   + intros handle values Read;rewrite input_syntax_list in Read;exact Read.
 - eapply expr_denotes_readers;[| | |exact Meaning].
   + intros;assumption.
   + intros;assumption.
   + intros handle values Read;rewrite input_syntax_list;exact Read.
Qed.
Lemma input_source_table input data m array counter schema handles:
 FrontSourceTable array counter schema(inputMemory input data m)handles<->FrontSourceTable array counter schema m handles.
Proof.
 split;intro Table;eapply front_table_frame_relation;[|exact Table| |exact Table];constructor;try reflexivity;repeat split;reflexivity.
Qed.
Lemma input_expr_table input data levels graph m handles values:
 FrontFullMemoryExprTable levels graph(inputMemory input data m)handles values<->FrontFullMemoryExprTable levels graph m handles values.
Proof.
 split;intros[nf[lf[Table Decoded]]];exists nf,lf;split.
 - exact(proj1(input_source_table input data m _ _ _ handles)Table).
 - eapply decoded_ids_preserve;[|exact Decoded].
   intros h value Read;exact(proj1(input_expr_meaning input data levels graph m nf lf h value)Read).
 - exact(proj2(input_source_table input data m _ _ _ handles)Table).
 - eapply decoded_ids_preserve;[|exact Decoded].
   intros h value Read;exact(proj2(input_expr_meaning input data levels graph m nf lf h value)Read).
Qed.
Lemma input_name_meaning input data m h value:
 FrontNameMeaning(inputMemory input data m)h value<->FrontNameMeaning m h value.
Proof.
 split;intros[fuel Read];exists fuel.
 - rewrite input_syntax_name in Read;exact Read.
 - rewrite input_syntax_name;exact Read.
Qed.
Lemma input_level_meaning input data levels m h value:
 FrontLevelMeaning levels(inputMemory input data m)h value<->FrontLevelMeaning levels m h value.
Proof.
 split;intros[nf[lf Read]];exists nf,lf.
 - rewrite input_syntax_name in Read;exact Read.
 - rewrite input_syntax_name;exact Read.
Qed.
Lemma input_name_table input data m handles values:
 FrontNameTable(inputMemory input data m)handles values<->FrontNameTable m handles values.
Proof.
 split;intros[Table Decoded];split.
 - exact(proj1(input_source_table input data m _ _ _ handles)Table).
 - eapply decoded_ids_preserve;[|exact Decoded].
   intros h value Read;exact(proj1(input_name_meaning input data m h value)Read).
 - exact(proj2(input_source_table input data m _ _ _ handles)Table).
 - eapply decoded_ids_preserve;[|exact Decoded].
   intros h value Read;exact(proj2(input_name_meaning input data m h value)Read).
Qed.
Lemma input_level_table input data levels m handles values:
 FrontLevelTable levels(inputMemory input data m)handles values<->FrontLevelTable levels m handles values.
Proof.
 split;intros[Stores[Table Decoded]];split.
 - exact(proj1(input_level_stores input data levels m)Stores).
 - split;[exact(proj1(input_source_table input data m _ _ _ handles)Table)|];eapply decoded_ids_preserve;[|exact Decoded].
   intros h value Read;exact(proj1(input_level_meaning input data levels m h value)Read).
 - exact(proj2(input_level_stores input data levels m)Stores).
 - split;[exact(proj2(input_source_table input data m _ _ _ handles)Table)|];eapply decoded_ids_preserve;[|exact Decoded].
   intros h value Read;exact(proj2(input_level_meaning input data levels m h value)Read).
Qed.
Lemma input_eight_source input data names levels lists graph m handles nameHandles levelHandles st:
 EightSourceState names levels lists graph(inputMemory input data m)handles nameHandles levelHandles st<->
 EightSourceState names levels lists graph m handles nameHandles levelHandles st.
Proof.
 split;intros[Shared Pool NB LB UB Lists Observed Stores Constants Exprs Levels Names];constructor;try exact Pool;try exact NB;try exact LB;try exact UB.
 - exact(proj1(input_name_level input data names levels m)Shared).
 - exact(proj1(input_universe_columns input data m _ _ _)Lists).
 - exact(proj1(input_expr_observed input data graph m)Observed).
 - exact(proj1(input_triple_stores input data graph m)Stores).
 - exact(proj1(input_constant_store input data graph m)Constants).
 - exact(proj1(input_expr_table input data levels graph m handles _)Exprs).
 - exact(proj1(input_level_table input data levels m levelHandles _)Levels).
 - exact(proj1(input_name_table input data m nameHandles _)Names).
 - exact(proj2(input_name_level input data names levels m)Shared).
 - exact(proj2(input_universe_columns input data m _ _ _)Lists).
 - exact(proj2(input_expr_observed input data graph m)Observed).
 - exact(proj2(input_triple_stores input data graph m)Stores).
 - exact(proj2(input_constant_store input data graph m)Constants).
 - exact(proj2(input_expr_table input data levels graph m handles _)Exprs).
 - exact(proj2(input_level_table input data levels m levelHandles _)Levels).
 - exact(proj2(input_name_table input data m nameHandles _)Names).
Qed.
Theorem input_ten_source input data names levels lists graph persistent scratch m handles nameHandles levelHandles st:
 TenSourceState names levels lists graph persistent scratch(inputMemory input data m)handles nameHandles levelHandles st<->
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st.
Proof.
 split;intros[Earlier Literals];constructor.
 - exact(proj1(input_eight_source input data names levels lists graph m handles nameHandles levelHandles st)Earlier).
 - exact(proj1(input_literal_graph input data graph m persistent scratch)Literals).
 - exact(proj2(input_eight_source input data names levels lists graph m handles nameHandles levelHandles st)Earlier).
 - exact(proj2(input_literal_graph input data graph m persistent scratch)Literals).
Qed.
Theorem input_parameter_ready input data m:
 ParamReady(inputMemory input data m)<->ParamReady m.
Proof. reflexivity. Qed.
Theorem input_work_small input data m slot:
 WorkSmall(inputMemory input data m)slot<->WorkSmall m slot.
Proof. reflexivity. Qed.
End AguaLInputFrontendFrame.
Print Assumptions AguaLInputFrontendFrame.input_ten_source.
