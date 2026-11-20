(** Exact logical replacement of constant rows; all other expression nodes and
    the persistent/scratch selection remain the same. *)
From ConLeche Require Import AguaLArenaExprGraph.
Import AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLArenaExprConstUpdate.
Definition exprWithConsts rows consts:=ExprTables(bvarRows rows)(fvarRows rows)(sortRows rows)consts(appRows rows)
 (lamRows rows)(forallRows rows)(letRows rows)(litRows rows)(projRows rows).
Definition exprConstUpdate graph persistent scratch:=ExprGraph
 (exprWithConsts(persistentExprs graph)persistent)(exprWithConsts(scratchExprs graph)scratch)(exprScratchOpen graph).
End AguaLArenaExprConstUpdate.
