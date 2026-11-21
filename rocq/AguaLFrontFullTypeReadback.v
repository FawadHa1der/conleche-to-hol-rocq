(** Every expression related by the complete physical source-ID invariant
    has a successful finite concrete memory decoding, including its leaves. *)
From ConLeche Require Import Syntax AguaLArenaExprObservation AguaLArenaExprDenotation AguaLArenaExprSyntax
 AguaLArenaExprMeaningReadback AguaLArenaFullExprMemory AguaLFrontFullMemoryExprTable.
Import AguaLArenaExprObservation AguaLArenaExprDenotation AguaLArenaExprSyntax
 AguaLArenaExprMeaningReadback AguaLArenaFullExprMemory AguaLFrontFullMemoryExprTable.
Unset Implicit Arguments.
Module AguaLFrontFullTypeReadback.
Theorem full_type_readback levels graph m nf lf h ty:
 ExprObserved graph m->FullMemoryExprMeaning levels graph m nf lf h ty->
 exists fuel,denoteFullMemoryExpr levels m nf lf fuel h=Some ty.
Proof.
 intros Observed Meaning;exists(exprDepth Syntax.Name Syntax.Level(syntaxToExpr ty)).
 unfold denoteFullMemoryExpr;unfold FullMemoryExprMeaning in Meaning.
 rewrite(expr_meaning_memory _ _ _ graph m h ty Observed Meaning);cbn;rewrite syntax_expr_roundtrip;reflexivity.
Qed.
End AguaLFrontFullTypeReadback.
Print Assumptions AguaLFrontFullTypeReadback.full_type_readback.
