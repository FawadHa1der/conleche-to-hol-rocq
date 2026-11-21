(** The complete expression-state invariant adds the actual shared literal
    raw-key table to all concrete arena and source-ID meanings. *)
From ConLeche Require Import AguaLArenaNameLevelState AguaLArenaExprGraph AguaLArenaExprLiteralUpdate AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation AguaLFrontEightSourceState AguaLFrontLiteralRestore AguaLFrontFullMemoryExprFrame AguaLFrontTableFrame.
Import AguaLArenaNameLevelState AguaLArenaExprGraph AguaLArenaExprLiteralUpdate AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore
 AguaLArenaUniverseListGraph AguaLArenaUniverseListRelation AguaLFrontEightSourceState AguaLFrontLiteralRestore AguaLFrontFullMemoryExprFrame AguaLFrontTableFrame.
Unset Implicit Arguments.
Module AguaLFrontTenSourceState.
Record TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles st:Prop:={
 ten_earlier:EightSourceState names levels lists graph m handles nameHandles levelHandles st;
 ten_literals:LiteralGraphStore graph m persistent scratch
}.
Theorem restore_ten_source_state names levels lists old graph persistent scratch m handles nameHandles levelHandles st:
 EightSourceState names levels lists graph m handles nameHandles levelHandles st->LiteralGraphStore old m persistent scratch->
 TenSourceState names levels lists(exprLiteralUpdate graph(literalProjectedRows persistent)(literalProjectedRows scratch))persistent scratch m handles nameHandles levelHandles st.
Proof.
 intros[Shared Pool NameBounds LitBounds ListBounds Lists Observed Stores Consts Exprs Levels Names]Literals.
 destruct(restore_literal_stores old graph m persistent scratch Observed Stores Consts Literals)
 as(Observed' & Stores' & Consts' & Literals' & Extend).
 constructor;[constructor;try assumption|exact Literals'].
 eapply full_memory_expr_table_frame;try exact Exprs;try exact Extend;try exact(state_names _ _ _ Shared);
 try exact(universe_list_store_observed lists m(proj1 Lists)).
 - intros h xs Read;exact Read.
 - apply front_table_frame_refl.
Qed.
End AguaLFrontTenSourceState.
Print Assumptions AguaLFrontTenSourceState.restore_ten_source_state.
