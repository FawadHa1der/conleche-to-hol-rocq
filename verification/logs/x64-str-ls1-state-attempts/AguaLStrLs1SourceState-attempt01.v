(** Actual singleton-list allocation preserves the complete eight-constructor
    source state, with an extended universe-list graph. In particular the
    next call receives the same allocation bounds and concrete ID meanings. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaNameLevelState
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
 AguaLFrontTableFrame AguaLFrontStringIdFrame AguaLFrontUniverseListMemoryFrame
 AguaLFrontUniverseListStateFrame AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame
 AguaLFrontNameTableFrame AguaLFrontLevelTableFrame AguaLFrontFullMemoryExprTable
 AguaLFrontExprTable AguaLFrontEightSourceState AguaLStrLs1Preservation AguaLStrLs1Bounds
 AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaNameLevelState
 AguaLArenaUniverseListGraph AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
 AguaLFrontTableFrame AguaLFrontStringIdFrame AguaLFrontUniverseListMemoryFrame
 AguaLFrontUniverseListStateFrame AguaLFrontConstantPrefixFrame AguaLFrontConstantCallFrame
 AguaLFrontNameTableFrame AguaLFrontLevelTableFrame AguaLFrontFullMemoryExprTable
 AguaLFrontExprTable AguaLFrontEightSourceState.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLStrLs1SourceState.

Lemma prefix_expr_frame m final:ConstantPrefixFrame m final->
 FrontTableFrame 66(W 72)(MemoSchema 74(W 68))m final.
Proof.
 intros(written & Write & Prefix & Top & Intern);eapply front_table_frame_trans.
 - exact(string_expr_table_frame m written Write).
 - exact(universe_list_extra_expr_table written final Intern).
Qed.

Lemma prefix_name_frame m final:ConstantPrefixFrame m final->
 FrontTableFrame 64(W 70)(MemoSchema 72(W 64))m final.
Proof.
 intros(written & Write & Prefix & Top & Intern);eapply front_table_frame_trans.
 - exact(proj1(string_front_tables_frame m written Write)).
 - exact(universe_list_extra_name_table written final Intern).
Qed.

Lemma prefix_level_frame m final:ConstantPrefixFrame m final->
 FrontTableFrame 65(W 71)(MemoSchema 73(W 66))m final.
Proof.
 intros(written & Write & Prefix & Top & Intern);eapply front_table_frame_trans.
 - exact(proj2(string_front_tables_frame m written Write)).
 - exact(universe_list_extra_level_table written final Intern).
Qed.

Theorem loaded names levels lists graph handles nameHandles levelHandles scan fuel s value values final:
 EightSourceState names levels lists graph(heap s)handles nameHandles levelHandles scan->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_ls1"[value]s=Ok(values,final)->
 exists lists' handle,values=[handle] /\UniverseListViewsExtend lists lists' /\
 EightSourceState names levels lists' graph(heap final)handles nameHandles levelHandles scan.
Proof.
 intros State Run.
 destruct State as[Names Pool NameBounds LiteralBounds ListBounds Store Exprs Triples Constants ExprIds LevelIds NameIds].
 destruct(AguaLStrLs1Preservation.loaded names levels graph lists fuel s value values final
  Pool NameBounds LiteralBounds ListBounds Names Exprs Store Run)
 as(AfterPool & AfterNames & AfterExprs & Prefix & Word & Top & Erec & lists' & handle & Values & Observed & AfterStore & Extend).
 destruct(AguaLStrLs1Bounds.loaded lists fuel s value values final Pool NameBounds LiteralBounds ListBounds Store Run)
 as(AfterNameBounds & AfterLiteralBounds & AfterListBounds).
 destruct(AguaLStrLs1Bounds.constructor_stores graph fuel s value values final Pool Triples Constants Run)
 as[AfterTriples AfterConstants].
 pose proof(AguaLStrLs1Bounds.prefix_frame fuel s value values final Pool Run)as Frame.
 exists lists',handle;split;[exact Values|split;[exact Extend|constructor]].
 - exact AfterNames.
 - exact AfterPool.
 - exact AfterNameBounds.
 - exact AfterLiteralBounds.
 - exact AfterListBounds.
 - exact AfterStore.
 - exact AfterExprs.
 - exact AfterTriples.
 - exact AfterConstants.
 - destruct ExprIds as[nf[lf[Table Decoded]]];exists nf,lf;split.
   + eapply front_table_frame_relation;[exact(prefix_expr_frame _ _ Frame)|exact Table].
   + exact(full_memory_expr_decoded_extend names levels lists lists' graph graph(heap s)(heap final)
      nf lf nf lf handles _(state_names _ _ _ Names)(state_names _ _ _ AfterNames)
      (universe_list_store_observed lists(heap s)(proj1 Store))Observed Extend
      (fun _ _ H=>H)(le_n _)(le_n _)Decoded).
 - exact(front_level_table_names_frame names names levels(heap s)(heap final)levelHandles _
    (state_names _ _ _ Names)(state_names _ _ _ AfterNames)(fun _ _ H=>H)
    (state_levels _ _ _ AfterNames)(prefix_level_frame _ _ Frame)LevelIds).
 - exact(front_name_table_frame names names(heap s)(heap final)nameHandles _
    (state_names _ _ _ Names)(state_names _ _ _ AfterNames)(fun _ _ H=>H)(prefix_name_frame _ _ Frame)NameIds).
Qed.
End AguaLStrLs1SourceState.
Print Assumptions AguaLStrLs1SourceState.loaded.
