(** Soundness and completeness of the defined finite expression readback.
    Sufficient expression depth is proved from each finite derivation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation.
Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation.
Unset Implicit Arguments.
Module AguaLArenaExprDenotationProof.
Theorem denote_expr_sound N L names levels lists graph fuel h tree:
 denoteExpr N L names levels lists graph fuel h=Some tree->ExprDenotes N L names levels lists graph h tree.
Proof.
 revert h tree;induction fuel as[|fuel IH];intros h tree Run;[discriminate|].
 cbn[denoteExpr]in Run;destruct(exprView graph h)as[node|]eqn:View;[|discriminate].
 destruct node.
 all:repeat match type of Run with
 |context[denoteExpr ?NN ?LL ?ns ?lv ?ls ?gr ?f ?child]=>
   destruct(denoteExpr NN LL ns lv ls gr f child)eqn:?;try discriminate
 |context[option_map ?mapfn ?input]=>destruct input eqn:?;cbn[option_map]in Run;try discriminate
 |context[exprOpt2 ?mapfn ?aa ?bb]=>destruct aa eqn:?;destruct bb eqn:?;cbn[exprOpt2]in Run;try discriminate
 |context[exprOpt3 ?mapfn ?aa ?bb ?cc]=>destruct aa eqn:?;destruct bb eqn:?;destruct cc eqn:?;cbn[exprOpt3]in Run;try discriminate end.
 all:injection Run as Tree;subst tree;econstructor;eauto.
Qed.
Theorem denote_expr_complete N L names levels lists graph h tree:
 ExprDenotes N L names levels lists graph h tree->forall fuel,
 (exprDepth N L tree<=fuel)%nat->denoteExpr N L names levels lists graph fuel h=Some tree.
Proof.
 intro Denotes;induction Denotes;intros[|fuel]Bound;cbn[exprDepth]in Bound;try lia;
 cbn[denoteExpr];rewrite H;cbn[exprOpt2 exprOpt3 option_map].
 - reflexivity.
 - rewrite IHDenotes by lia;reflexivity.
 - now rewrite H0.
 - now rewrite H0,H1.
 - rewrite IHDenotes1,IHDenotes2 by lia;reflexivity.
 - rewrite IHDenotes1,IHDenotes2 by lia;reflexivity.
 - rewrite IHDenotes1,IHDenotes2 by lia;reflexivity.
 - rewrite IHDenotes1,IHDenotes2,IHDenotes3 by lia;reflexivity.
 - reflexivity.
 - rewrite H0,IHDenotes by lia;reflexivity.
Qed.
Theorem expr_denotes_finite N L names levels lists graph h tree:
 ExprDenotes N L names levels lists graph h tree->exists fuel,denoteExpr N L names levels lists graph fuel h=Some tree.
Proof. intro Denotes;exists(exprDepth N L tree);apply denote_expr_complete;[exact Denotes|lia]. Qed.
End AguaLArenaExprDenotationProof.
Print Assumptions AguaLArenaExprDenotationProof.denote_expr_sound.
Print Assumptions AguaLArenaExprDenotationProof.denote_expr_complete.
