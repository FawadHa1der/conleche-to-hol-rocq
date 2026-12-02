(** Each physical graph node exposes exactly its source references and
    strictly smaller children; no expected expression decoder is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaLArenaExprGraph AguaLArenaExprDenotation AguaLArenaExprSyntax
 AguaLArenaExprMeaningExtension SourceUsedConstantsReferences SourceUsedConstantsSequence AguaLHoistHandleModel.
Import ListNotations X64Words AguaLArenaExprGraph AguaLArenaExprDenotation AguaLArenaExprSyntax
 AguaLArenaExprMeaningExtension SourceUsedConstantsReferences SourceUsedConstantsSequence AguaLHoistHandleModel.
Unset Implicit Arguments.
Open Scope nat_scope.
Module AguaLHoistSourceView.
Theorem from_tree names levels lists graph key tree:
 ExprDenotes Name Level names levels lists graph key tree->FrontExprMeaning names levels lists graph key(exprToSyntax tree).
Proof. unfold FrontExprMeaning;rewrite expr_syntax_roundtrip;exact(fun Meaning=>Meaning). Qed.
Theorem tree_view names levels lists graph key tree:
 ExprDenotes Name Level names levels lists graph key tree->
 exists node added expressions,exprView graph key=Some node/\direct names node=Some added/\
 Forall2(FrontExprMeaning names levels lists graph)(children node)expressions/\
 references(exprToSyntax tree)=added++referencesMany expressions/\
 Forall(fun child=>treeSize child<treeSize(exprToSyntax tree))expressions.
Proof.
 intro Meaning;destruct Meaning.
 - exists(NodeBvar i),[],[];repeat split;try assumption;constructor.
 - exists(NodeFvar i ty),[],[exprToSyntax a];split;[exact H|split;[reflexivity|split]].
   + constructor;[apply from_tree;exact Meaning|constructor].
   + cbn[exprToSyntax references referencesMany concat map app];rewrite app_nil_r;split;[reflexivity|repeat (apply Forall_cons);try apply Forall_nil;cbn[treeSize];lia].
 - exists(NodeSort u),[],[];repeat split;try assumption;constructor.
 - exists(NodeConst n us),[a],[];split;[exact H|split;[cbn[direct];rewrite H0;reflexivity|]].
   repeat split;constructor.
 - exists(NodeApp fn arg),[],[exprToSyntax a;exprToSyntax b];split;[exact H|split;[reflexivity|split]].
   + constructor;[apply from_tree;exact Meaning1|constructor;[apply from_tree;exact Meaning2|constructor]].
   + cbn[exprToSyntax references referencesMany concat map app];rewrite app_nil_r;split;[reflexivity|repeat (apply Forall_cons);try apply Forall_nil;cbn[treeSize];lia].
 - exists(NodeLam ty body),[],[exprToSyntax a;exprToSyntax b];split;[exact H|split;[reflexivity|split]].
   + constructor;[apply from_tree;exact Meaning1|constructor;[apply from_tree;exact Meaning2|constructor]].
   + cbn[exprToSyntax references referencesMany concat map app];rewrite app_nil_r;split;[reflexivity|repeat (apply Forall_cons);try apply Forall_nil;cbn[treeSize];lia].
 - exists(NodeForall ty body),[],[exprToSyntax a;exprToSyntax b];split;[exact H|split;[reflexivity|split]].
   + constructor;[apply from_tree;exact Meaning1|constructor;[apply from_tree;exact Meaning2|constructor]].
   + cbn[exprToSyntax references referencesMany concat map app];rewrite app_nil_r;split;[reflexivity|repeat (apply Forall_cons);try apply Forall_nil;cbn[treeSize];lia].
 - exists(NodeLet ty value body),[],[exprToSyntax a;exprToSyntax b;exprToSyntax c];split;[exact H|split;[reflexivity|split]].
   + constructor;[apply from_tree;exact Meaning1|constructor;[apply from_tree;exact Meaning2|constructor;[apply from_tree;exact Meaning3|constructor]]].
   + cbn[exprToSyntax references referencesMany concat map app];rewrite app_nil_r;split;[reflexivity|repeat (apply Forall_cons);try apply Forall_nil;cbn[treeSize];lia].
 - exists(NodeLit lit),[],[];repeat split;try assumption;constructor.
 - exists(NodeProj n i value),[a],[exprToSyntax b];split;[exact H|split;[cbn[direct];rewrite H0;reflexivity|split]].
   + constructor;[apply from_tree;exact Meaning|constructor].
   + cbn[exprToSyntax references referencesMany concat map app];rewrite app_nil_r;split;[reflexivity|repeat (apply Forall_cons);try apply Forall_nil;cbn[treeSize];lia].
Qed.
Theorem source_view names levels lists graph key expression:
 FrontExprMeaning names levels lists graph key expression->
 exists node added expressions,exprView graph key=Some node/\direct names node=Some added/\
 Forall2(FrontExprMeaning names levels lists graph)(children node)expressions/\
 references expression=added++referencesMany expressions/\Forall(fun child=>treeSize child<treeSize expression)expressions.
Proof.
 intro Meaning;pose proof(tree_view _ _ _ _ _ _ Meaning)as View;rewrite syntax_expr_roundtrip in View;exact View.
Qed.
End AguaLHoistSourceView.
Print Assumptions AguaLHoistSourceView.source_view.
