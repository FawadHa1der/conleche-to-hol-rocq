(** Actual expr_node constructor calls with exact caller-frame restoration.
    The sort branch includes its real level lookup before real interning. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLCallReframe AguaLFrontExprNodeCode.
Import ListNotations X64Words AguaL AguaLCallReframe AguaLFrontExprNodeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontExprNodeCalls.
Definition exprSortRun p k levelName sortName index s:=
 r<-invoke p k levelName[index]s;;let '(values,after):=r in
 firstCallResult(invoke p k sortName[hd(W 0)values]after).
Local Opaque word byte U W invoke.
Theorem expr_node_return_restore p k name args s ls values:
 evalArgs args(State(heap s)ls)=Ok values->
 (r<-step p k(exprNodeReturn name args)(State(heap s)ls);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 firstCallResult(invoke p k name values s).
Proof.
 intro Args;unfold exprNodeReturn;cbn[step];rewrite Args;cbn[bind].
 rewrite <-call_first_restore with(ls:=ls).
 destruct(invoke p k name values(State(heap s)ls))as[[returned after]|error];
 cbn[bind step evalArgs evalE setLocs setLoc locals heap Nat.eqb hd tl retVal];reflexivity.
Qed.
Theorem expr_node_sort_restore p k levelName sortName s ls index:
 ls 1%nat=index->
 (r<-step p k(exprNodeSort levelName sortName)(State(heap s)ls);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 exprSortRun p k levelName sortName index s.
Proof.
 intro Index.
 assert(Reframe:exprSortRun p k levelName sortName index s=
 (r<-invoke p k levelName[index](State(heap s)ls);;let '(values,after):=r in
 firstCallResult(invoke p k sortName[hd(W 0)values](State(heap after)(locals s))))).
 { unfold exprSortRun;rewrite(call_heap_continuation (list word*state) p k levelName[index]s ls
   (fun values m=>firstCallResult(invoke p k sortName[hd(W 0)values](State m(locals s))))).
   symmetry;exact(call_restored_bind (list word*state) p k levelName[index]s
   (fun values after=>firstCallResult(invoke p k sortName[hd(W 0)values]after))). }
 rewrite Reframe;unfold exprNodeSort;cbn[step evalArgs evalE bind locals];rewrite Index.
 destruct(invoke p k levelName[index](State(heap s)ls))as[[values after]|error];cbn[bind];[|reflexivity].
 apply(expr_node_return_restore p k sortName[Var 4](State(heap after)(locals s))
 (locals(setLocs after[4%nat]values))[hd(W 0)values]);reflexivity.
Qed.
End AguaLFrontExprNodeCalls.
Print Assumptions AguaLFrontExprNodeCalls.expr_node_sort_restore.
