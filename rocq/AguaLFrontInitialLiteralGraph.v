(** The actual empty arena initializes the complete shared literal table and
    its expression-row projection, with no live default discriminator. *)
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable AguaLArenaInitialStorage AguaLArenaExprGraph
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore.
Import X64Words AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable AguaLArenaInitialStorage AguaLArenaExprGraph
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawProjection AguaLArenaLiteralGraphStore.
Unset Implicit Arguments.
Module AguaLFrontInitialLiteralGraph.
Definition emptyLiteralRaw:=empty literalRawKey(handle ExprKind)word.
Theorem empty_literal_graph m:EmptyConstructorStores m->LiteralGraphStore emptyExprGraph m emptyLiteralRaw emptyLiteralRaw.
Proof.
 intro Empty;constructor.
 - exact(Empty CLit _ _ _ _ _ _).
 - apply literal_raw_valid_empty.
 - apply literal_raw_valid_empty.
 - reflexivity.
 - reflexivity.
Qed.
End AguaLFrontInitialLiteralGraph.
Print Assumptions AguaLFrontInitialLiteralGraph.empty_literal_graph.
