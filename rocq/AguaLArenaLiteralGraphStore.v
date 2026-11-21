(** The full shared literal store accompanies its exact expression-row projection.
    Hash-consing remains over actual discriminator/limb keys; semantic observation
    uses their computed literal values. *)
From ConLeche Require Import AguaLArenaExprGraph AguaLArenaLiteralRawRelation AguaLArenaLiteralRawProjection.
Import AguaLArenaExprGraph AguaLArenaLiteralRawRelation AguaLArenaLiteralRawProjection.
Unset Implicit Arguments.
Module AguaLArenaLiteralGraphStore.
Record LiteralGraphStore graph m persistent scratch:Prop:={
 literal_graph_raw:LiteralRawStore m(exprScratchOpen graph)persistent scratch;
 literal_graph_valid_p:LiteralRawValid persistent;
 literal_graph_valid_s:LiteralRawValid scratch;
 literal_graph_project_p:litRows(persistentExprs graph)=literalProjectedRows persistent;
 literal_graph_project_s:litRows(scratchExprs graph)=literalProjectedRows scratch
}.
End AguaLArenaLiteralGraphStore.
