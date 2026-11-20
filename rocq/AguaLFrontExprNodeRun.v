(** Complete real expr_node invocation equation. Every selected constructor
    is an actual call, and every failure is retained exactly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFrontExprNodeCode
 AguaLFrontExprNodeDispatch AguaLFrontExprNodeCalls.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFrontExprNodeCode
 AguaLFrontExprNodeDispatch AguaLFrontExprNodeCalls.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprNodeRun.
Definition exprNodeRun p k bvarName levelName sortName binName letName projName constName litName strName tag a b c s:=
 if eqb tag(W 8)then if eqb a(W 18446744073709551615)then Error(Aborted(W 580))
 else firstCallResult(invoke p k bvarName[a]s)else
 if eqb tag(W 9)then exprSortRun p k levelName sortName a s else
 if eqb tag(W 10)||(eqb tag(W 11)||eqb tag(W 12))then firstCallResult(invoke p k binName[tag;a;b]s)else
 if eqb tag(W 13)then firstCallResult(invoke p k letName[a;b;c]s)else
 if eqb tag(W 14)then firstCallResult(invoke p k projName[a;b;c]s)else
 if eqb tag(W 15)then firstCallResult(invoke p k constName[a;b]s)else
 if eqb tag(W 16)then firstCallResult(invoke p k litName[b;c]s)else
 if eqb tag(W 17)then firstCallResult(invoke p k strName[b;c]s)else Error(Aborted(W 0)).
Local Opaque word byte U W eqb invoke exec exprNodeReturn exprNodeSort.
Theorem expr_node_run p fuel name bvarName levelName sortName binName letName projName constName litName strName tag a b c s:
 lookup p name=Some(exactExprNode bvarName levelName sortName binName letName projName constName litName strName)->
 invoke p(exec p(Datatypes.S fuel))name[tag;a;b;c]s=
 exprNodeRun p(exec p fuel)bvarName levelName sortName binName letName projName constName litName strName tag a b c s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change((r<-step p(exec p fuel)(exprNodeBody bvarName levelName sortName binName letName projName constName litName strName)
 (State(heap s)(localsInit[tag;a;b;c]));;let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 exprNodeRun p(exec p fuel)bvarName levelName sortName binName letName projName constName litName strName tag a b c s).
 rewrite expr_node_dispatch;unfold exprNodeDispatch,exprNodeRun;cbn[locals localsInit nth].
 destruct(eqb tag(W 8));cbn[bind].
 - unfold exprNodeBvar;cbn[step evalC evalE evalCmp bind locals localsInit nth].
   destruct(eqb a(W 18446744073709551615));cbn[step evalE bind];[reflexivity|].
   apply expr_node_return_restore;reflexivity.
 - destruct(eqb tag(W 9));cbn[bind];[apply expr_node_sort_restore;reflexivity|].
   destruct(eqb tag(W 10));cbn[bind orb];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 11));cbn[bind orb];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 12));cbn[bind orb];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 13));cbn[bind];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 14));cbn[bind];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 15));cbn[bind];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 16));cbn[bind];[apply expr_node_return_restore;reflexivity|].
   destruct(eqb tag(W 17));cbn[bind];[apply expr_node_return_restore;reflexivity|reflexivity].
Qed.
End AguaLFrontExprNodeRun.
Print Assumptions AguaLFrontExprNodeRun.expr_node_run.
