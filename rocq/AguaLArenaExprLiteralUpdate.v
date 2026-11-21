(** Exact logical replacement of literal rows; all other expression nodes and
    the persistent/scratch selection remain the same. *)
From ConLeche Require Import AguaLArenaExprGraph.
Import AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLArenaExprLiteralUpdate.
Definition exprWithLiterals rows lits:=ExprTables(bvarRows rows)(fvarRows rows)(sortRows rows)(constRows rows)(appRows rows)
 (lamRows rows)(forallRows rows)(letRows rows)lits(projRows rows).
Definition exprLiteralUpdate graph persistent scratch:=ExprGraph
 (exprWithLiterals(persistentExprs graph)persistent)(exprWithLiterals(scratchExprs graph)scratch)(exprScratchOpen graph).
End AguaLArenaExprLiteralUpdate.
