(** A concrete handle has a unique finite expression denotation. This
    rules out confusing an unfinished ancestor with one of its children. *)
From Stdlib Require Import Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax AguaLArenaExprDenotation AguaLArenaExprDenotationProof AguaLArenaExprSyntax AguaLArenaExprMeaningExtension.
Import AguaLArenaExprDenotation AguaLArenaExprDenotationProof AguaLArenaExprSyntax AguaLArenaExprMeaningExtension.
Unset Implicit Arguments.
Module AguaLHoistMeaningUnique.
Theorem tree N L names levels lists graph key left right:
 ExprDenotes N L names levels lists graph key left->ExprDenotes N L names levels lists graph key right->left=right.
Proof.
 intros Left Right.
 pose proof(denote_expr_complete N L names levels lists graph key left Left(Nat.max(exprDepth N L left)(exprDepth N L right))ltac:(lia))as LRead.
 pose proof(denote_expr_complete N L names levels lists graph key right Right(Nat.max(exprDepth N L left)(exprDepth N L right))ltac:(lia))as RRead.
 rewrite LRead in RRead;injection RRead;auto.
Qed.
Theorem source names levels lists graph key left right:
 FrontExprMeaning names levels lists graph key left->FrontExprMeaning names levels lists graph key right->left=right.
Proof.
 intros Left Right;pose proof(tree _ _ _ _ _ _ _ _ _ Left Right)as Same.
 apply(f_equal exprToSyntax)in Same;rewrite !syntax_expr_roundtrip in Same;exact Same.
Qed.
End AguaLHoistMeaningUnique.
Print Assumptions AguaLHoistMeaningUnique.source.
