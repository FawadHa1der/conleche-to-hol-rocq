(** Exactly the three expression constructors using the original packed-pair
    protocol. Their graph update retains all other constructor tables. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable AguaLArenaExprGraph.
Import X64Words AguaLArenaHandle AguaLArenaSchemas AguaLArenaTable AguaLArenaExprGraph.
Unset Implicit Arguments.
Module AguaLArenaExprPackedUpdate.
Inductive packedExprKind:=PApp|PLam|PForall.
Definition packedExprConstructor k:=match k with PApp=>CApp|PLam=>CLam|PForall=>CForall end.
Definition packedExprNode k a b:=match k with PApp=>NodeApp a b|PLam=>NodeLam a b|PForall=>NodeForall a b end.
Definition packedExprRows k rows:=match k with PApp=>appRows rows|PLam=>lamRows rows|PForall=>forallRows rows end.
Definition exprWithPacked k rows updated:=ExprTables
 (bvarRows rows)(fvarRows rows)(sortRows rows)(constRows rows)
 (match k with PApp=>updated|_=>appRows rows end)
 (match k with PLam=>updated|_=>lamRows rows end)
 (match k with PForall=>updated|_=>forallRows rows end)
 (letRows rows)(litRows rows)(projRows rows).
Definition exprPackedUpdate k graph persistent scratch:=
 ExprGraph(exprWithPacked k(persistentExprs graph)persistent)(exprWithPacked k(scratchExprs graph)scratch)(exprScratchOpen graph).
Theorem packed_rows_updated k rows updated:packedExprRows k(exprWithPacked k rows updated)=updated.
Proof. destruct k;reflexivity. Qed.
Theorem packed_rows_update0 k graph persistent scratch:
 packedExprRows k(exprRowsAt(exprPackedUpdate k graph persistent scratch)(U(W 0)))=persistent.
Proof. change(packedExprRows k(exprWithPacked k(persistentExprs graph)persistent)=persistent);apply packed_rows_updated. Qed.
Theorem packed_rows_update1 k graph persistent scratch:
 packedExprRows k(exprRowsAt(exprPackedUpdate k graph persistent scratch)(U(W 1)))=scratch.
Proof. change(packedExprRows k(exprWithPacked k(scratchExprs graph)scratch)=scratch);apply packed_rows_updated. Qed.
End AguaLArenaExprPackedUpdate.
