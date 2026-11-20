(** Exact logical replacement of sort rows; all other expression nodes and
    the persistent/scratch selection remain the same. *)
From ConLeche Require Import AguaLArenaExprGraph.
Import AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLArenaExprSortUpdate.
Definition exprWithSorts rows sorts:=ExprTables(bvarRows rows)(fvarRows rows)sorts(constRows rows)(appRows rows)
 (lamRows rows)(forallRows rows)(letRows rows)(litRows rows)(projRows rows).
Definition exprSortUpdate graph persistent scratch:=ExprGraph
 (exprWithSorts(persistentExprs graph)persistent)(exprWithSorts(scratchExprs graph)scratch)(exprScratchOpen graph).
End AguaLArenaExprSortUpdate.
