(** Exact checker Expr specialization of the defined ten-constructor arena
    readback, with both structural roundtrips proved. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprDenotation AguaLArenaExprDenotationProof.
Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation AguaLArenaExprDenotationProof.
Unset Implicit Arguments.
Module AguaLArenaExprSyntax.
Definition literalToSyntax(lit:exprLiteral):Syntax.Literal:=match lit with
 |ExprNat n=>Syntax.LitNat n|ExprString text=>Syntax.LitStr text end.
Definition syntaxToLiteral(lit:Syntax.Literal):exprLiteral:=match lit with
 |Syntax.LitNat n=>ExprNat n|Syntax.LitStr text=>ExprString text end.
Fixpoint exprToSyntax(tree:exprTree Syntax.Name Syntax.Level):Syntax.Expr:=match tree with
 |TreeBvar i=>Syntax.EBVar i|TreeFvar i ty=>Syntax.EFVar i(exprToSyntax ty)
 |TreeSort u=>Syntax.ESort u|TreeConst n us=>Syntax.EConst n us
 |TreeApp a b=>Syntax.EApp(exprToSyntax a)(exprToSyntax b)
 |TreeLam a b=>Syntax.ELam(exprToSyntax a)(exprToSyntax b)
 |TreeForall a b=>Syntax.EForall(exprToSyntax a)(exprToSyntax b)
 |TreeLet a b c=>Syntax.ELet(exprToSyntax a)(exprToSyntax b)(exprToSyntax c)
 |TreeLit lit=>Syntax.ELit(literalToSyntax lit)
 |TreeProj n i value=>Syntax.EProj n i(exprToSyntax value)end.
Fixpoint syntaxToExpr(tree:Syntax.Expr):exprTree Syntax.Name Syntax.Level:=match tree with
 |Syntax.EBVar i=>TreeBvar i|Syntax.EFVar i ty=>TreeFvar i(syntaxToExpr ty)
 |Syntax.ESort u=>TreeSort u|Syntax.EConst n us=>TreeConst n us
 |Syntax.EApp a b=>TreeApp(syntaxToExpr a)(syntaxToExpr b)
 |Syntax.ELam a b=>TreeLam(syntaxToExpr a)(syntaxToExpr b)
 |Syntax.EForall a b=>TreeForall(syntaxToExpr a)(syntaxToExpr b)
 |Syntax.ELet a b c=>TreeLet(syntaxToExpr a)(syntaxToExpr b)(syntaxToExpr c)
 |Syntax.ELit lit=>TreeLit(syntaxToLiteral lit)
 |Syntax.EProj n i value=>TreeProj n i(syntaxToExpr value)end.
Lemma expr_syntax_roundtrip tree:syntaxToExpr(exprToSyntax tree)=tree.
Proof. induction tree;cbn[syntaxToExpr exprToSyntax];try congruence;destruct lit;reflexivity. Qed.
Lemma syntax_expr_roundtrip tree:exprToSyntax(syntaxToExpr tree)=tree.
Proof. induction tree;cbn[syntaxToExpr exprToSyntax];try congruence;destruct l;reflexivity. Qed.
Definition denoteSyntaxExpr names levels lists graph fuel h:=
 option_map exprToSyntax(denoteExpr Syntax.Name Syntax.Level names levels lists graph fuel h).
Theorem syntax_expr_sound names levels lists graph fuel h tree:
 denoteSyntaxExpr names levels lists graph fuel h=Some tree->
 ExprDenotes Syntax.Name Syntax.Level names levels lists graph h(syntaxToExpr tree).
Proof.
 unfold denoteSyntaxExpr;destruct(denoteExpr Syntax.Name Syntax.Level names levels lists graph fuel h)as[value|]eqn:Run;
 [|discriminate];intro E;injection E as Tree;subst tree;rewrite expr_syntax_roundtrip;apply denote_expr_sound with(fuel:=fuel);exact Run.
Qed.
Theorem syntax_expr_complete names levels lists graph h tree fuel:
 ExprDenotes Syntax.Name Syntax.Level names levels lists graph h(syntaxToExpr tree)->
 (exprDepth Syntax.Name Syntax.Level(syntaxToExpr tree)<=fuel)%nat->
 denoteSyntaxExpr names levels lists graph fuel h=Some tree.
Proof.
 intros Denotes Bound;unfold denoteSyntaxExpr;rewrite(denote_expr_complete Syntax.Name Syntax.Level names levels lists graph h(syntaxToExpr tree)Denotes fuel Bound).
 cbn[option_map];now rewrite syntax_expr_roundtrip.
Qed.
End AguaLArenaExprSyntax.
Print Assumptions AguaLArenaExprSyntax.syntax_expr_complete.
