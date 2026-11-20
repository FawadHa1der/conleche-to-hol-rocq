(** Exact logical replacement of the two bound-variable tables; all other
    expression constructor tables and the scratch flag remain explicit. *)
From ConLeche Require Import AguaLArenaExprGraph.
Import AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLArenaExprBvarUpdate.
Definition exprWithBvars rows bvars:=ExprTables bvars(fvarRows rows)(sortRows rows)(constRows rows)(appRows rows)
 (lamRows rows)(forallRows rows)(letRows rows)(litRows rows)(projRows rows).
Definition exprBvarUpdate graph persistent scratch:=ExprGraph
 (exprWithBvars(persistentExprs graph)persistent)(exprWithBvars(scratchExprs graph)scratch)(exprScratchOpen graph).
End AguaLArenaExprBvarUpdate.
