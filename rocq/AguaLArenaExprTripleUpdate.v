(** Let and projection graph updates retain all other expression tables. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable AguaLArenaExprGraph AguaLArenaTripleExprLayout.
Import X64Words AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable AguaLArenaExprGraph AguaLArenaTripleExprLayout.
Unset Implicit Arguments.
Module AguaLArenaExprTripleUpdate.
Definition exprWithTriple k rows updated:=ExprTables
 (bvarRows rows)(fvarRows rows)(sortRows rows)(constRows rows)(appRows rows)(lamRows rows)(forallRows rows)
 (match k with TLet=>updated|TProj=>letRows rows end)(litRows rows)
 (match k with TLet=>projRows rows|TProj=>updated end).
Definition exprTripleUpdate k graph persistent scratch:=
 ExprGraph(exprWithTriple k(persistentExprs graph)persistent)(exprWithTriple k(scratchExprs graph)scratch)(exprScratchOpen graph).
Theorem triple_rows_updated k rows updated:tripleExprRows k(exprWithTriple k rows updated)=updated.
Proof. destruct k;reflexivity. Qed.
Theorem triple_rows_update0 k graph persistent scratch:
 tripleExprRows k(exprRowsAt(exprTripleUpdate k graph persistent scratch)(U(W 0)))=persistent.
Proof. change(tripleExprRows k(exprWithTriple k(persistentExprs graph)persistent)=persistent);apply triple_rows_updated. Qed.
Theorem triple_rows_update1 k graph persistent scratch:
 tripleExprRows k(exprRowsAt(exprTripleUpdate k graph persistent scratch)(U(W 1)))=scratch.
Proof. change(tripleExprRows k(exprWithTriple k(scratchExprs graph)scratch)=scratch);apply triple_rows_updated. Qed.
End AguaLArenaExprTripleUpdate.
