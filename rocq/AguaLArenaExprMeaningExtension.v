(** Preservation of the defined recursive expression meaning when every old
    expression node keeps its exact view. Leaf readers are explicit parameters. *)
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprDenotation
 AguaLArenaExprDenotationProof AguaLArenaExprSyntax AguaLArenaExprBvarExtension.
Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation AguaLArenaExprDenotationProof
 AguaLArenaExprSyntax AguaLArenaExprBvarExtension.
Unset Implicit Arguments.
Module AguaLArenaExprMeaningExtension.
Local Opaque exprView U W.
Theorem expr_denotes_extend N L names levels lists before after h tree:
 ExprViewsExtend before after->ExprDenotes N L names levels lists before h tree->
 ExprDenotes N L names levels lists after h tree.
Proof.
 intros Views Meaning;unfold ExprViewsExtend in Views;induction Meaning.
 - apply denotes_bvar;apply Views;assumption.
 - eapply denotes_fvar;[apply Views;exact H|exact IHMeaning].
 - eapply denotes_sort;[apply Views;exact H|exact H0].
 - eapply denotes_const;[apply Views;exact H|exact H0|exact H1].
 - eapply denotes_app;[apply Views;exact H|exact IHMeaning1|exact IHMeaning2].
 - eapply denotes_lam;[apply Views;exact H|exact IHMeaning1|exact IHMeaning2].
 - eapply denotes_forall;[apply Views;exact H|exact IHMeaning1|exact IHMeaning2].
 - eapply denotes_let;[apply Views;exact H|exact IHMeaning1|exact IHMeaning2|exact IHMeaning3].
 - apply denotes_lit;apply Views;assumption.
 - eapply denotes_proj;[apply Views;exact H|exact H0|exact IHMeaning].
Qed.
Definition FrontExprMeaning names levels lists graph h (value:Syntax.Expr):=
 ExprDenotes Syntax.Name Syntax.Level names levels lists graph h(syntaxToExpr value).
Theorem front_expr_meaning_extend names levels lists before after:
 ExprViewsExtend before after->forall h value,
 FrontExprMeaning names levels lists before h value->FrontExprMeaning names levels lists after h value.
Proof. intros Ext h value Meaning;exact(expr_denotes_extend _ _ _ _ _ _ _ _ _ Ext Meaning). Qed.
End AguaLArenaExprMeaningExtension.
Print Assumptions AguaLArenaExprMeaningExtension.front_expr_meaning_extend.
