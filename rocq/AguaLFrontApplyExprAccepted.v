(** Acceptance of the real expression application supplies all three
    actual child executions and the exact checked 32-bit expression handle. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyExprCode AguaLFrontApplyExprFinish
 AguaLFrontApplyExprNodeRun AguaLFrontApplyExprRun.
Import ListNotations X64Words AguaL AguaLFrontApplyExprCode AguaLFrontApplyExprFinish
 AguaLFrontApplyExprNodeRun AguaLFrontApplyExprRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyExprAccepted.
Theorem expr_apply_accepted p fuel name freshName nodeName putName s tag index a b c returned final:
 lookup p name=Some(exactApplyExpr freshName nodeName putName)->
 invoke p(exec p(Datatypes.S fuel))name[tag;index;a;b;c]s=Ok(returned,final)->
 returned=[W 0] /\ exists freshValues afterFresh nodeValues afterNode putValues,
 invoke p(exec p fuel)freshName[index]s=Ok(freshValues,afterFresh) /\
 invoke p(exec p fuel)nodeName[tag;a;b;c]afterFresh=Ok(nodeValues,afterNode) /\
 U(hd(W 0)nodeValues)<4294967296 /\
 invoke p(exec p fuel)putName[index;hd(W 0)nodeValues]afterNode=Ok(putValues,final).
Proof.
 intros Lookup Run;rewrite(expr_apply_run p fuel name freshName nodeName putName s tag index a b c Lookup)in Run.
 unfold exprApplyRun,exprApplyNodeRun,exprApplyFinishRun,exprPutResult in Run.
 destruct(invoke p(exec p fuel)freshName[index]s)as[[freshValues afterFresh]|error]eqn:Fresh;
 cbn[bind]in Run;[|discriminate].
 destruct(invoke p(exec p fuel)nodeName[tag;a;b;c]afterFresh)as[[nodeValues afterNode]|error]eqn:Node;
 cbn[bind]in Run;[|discriminate].
 destruct(U(W 4294967296)<=?U(hd(W 0)nodeValues))eqn:Bound;[discriminate|].
 destruct(invoke p(exec p fuel)putName[index;hd(W 0)nodeValues]afterNode)as[[putValues afterPut]|error]eqn:Put;
 [|discriminate].
 injection Run as Return Final;subst returned final;split;[reflexivity|].
 exists freshValues,afterFresh,nodeValues,afterNode,putValues;split;[first[exact Fresh|reflexivity]|];split;[exact Node|];split.
 - apply Z.leb_gt in Bound;change(U(hd(W 0)nodeValues)<4294967296)in Bound.
   exact Bound.
 - exact Put.
Qed.
End AguaLFrontApplyExprAccepted.
Print Assumptions AguaLFrontApplyExprAccepted.expr_apply_accepted.
