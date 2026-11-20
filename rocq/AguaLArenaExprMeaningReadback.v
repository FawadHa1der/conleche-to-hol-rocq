(** Every related source expression has finite direct physical readback and
    an actual 32-bit handle. This is derived from the expression graph. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaLArenaHandle AguaLArenaExprGraph AguaLArenaExprGraphView
 AguaLArenaExprDenotation AguaLArenaExprDenotationProof AguaLArenaExprSyntax
 AguaLArenaExprObservation AguaLArenaExprMemoryReadback AguaLArenaExprMeaningExtension.
Import X64Words AguaLArenaHandle AguaLArenaExprGraph AguaLArenaExprGraphView
 AguaLArenaExprDenotation AguaLArenaExprDenotationProof AguaLArenaExprSyntax
 AguaLArenaExprObservation AguaLArenaExprMemoryReadback AguaLArenaExprMeaningExtension.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprMeaningReadback.
Theorem expr_meaning_fit names levels lists graph h value:
 FrontExprMeaning names levels lists graph h value->U h<4294967296.
Proof.
 intro Meaning;destruct Meaning;
 match goal with View:exprView _ _=Some _|-_=>exact(expr_view_fit _ _ _ View)end.
Qed.
Theorem expr_meaning_memory names levels lists graph m h value:
 ExprObserved graph m->FrontExprMeaning names levels lists graph h value->
 denoteMemoryExpr Syntax.Name Syntax.Level names levels lists m
 (exprDepth Syntax.Name Syntax.Level(syntaxToExpr value))h=Some(syntaxToExpr value).
Proof.
 intros Observed Meaning;rewrite(expr_memory_readback _ _ _ _ _ _ _ Observed).
 apply denote_expr_complete;[exact Meaning|apply Nat.le_refl].
Qed.
End AguaLArenaExprMeaningReadback.
Print Assumptions AguaLArenaExprMeaningReadback.expr_meaning_memory.
