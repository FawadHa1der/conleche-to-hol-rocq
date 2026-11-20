(** Finite expression readback directly from concrete memory, proved equal
    to the logical ten-table graph without a supplied expression decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation
 AguaLArenaExprPhysical AguaLArenaExprObservation AguaLArenaExprPhysicalReadback.
Import X64Words AguaLArenaExprGraph AguaLArenaExprDenotation AguaLArenaExprPhysical
 AguaLArenaExprObservation AguaLArenaExprPhysicalReadback.
Unset Implicit Arguments.
Module AguaLArenaExprMemoryReadback.
Fixpoint denoteMemoryExpr N L(names:word->option N)(levels:word->option L)(lists:word->option(list L))m fuel h:option(exprTree N L):=
 match fuel with O=>None|Datatypes.S rest=>match physicalExprView m h with
 |None=>None
 |Some(NodeBvar i)=>Some(TreeBvar(Z.to_nat(U i)))
 |Some(NodeFvar i ty)=>option_map(TreeFvar(Z.to_nat(U i)))(denoteMemoryExpr N L names levels lists m rest ty)
 |Some(NodeSort u)=>option_map TreeSort(levels u)
 |Some(NodeConst n us)=>exprOpt2 TreeConst(names n)(lists us)
 |Some(NodeApp fn arg)=>exprOpt2 TreeApp(denoteMemoryExpr N L names levels lists m rest fn)(denoteMemoryExpr N L names levels lists m rest arg)
 |Some(NodeLam ty body)=>exprOpt2 TreeLam(denoteMemoryExpr N L names levels lists m rest ty)(denoteMemoryExpr N L names levels lists m rest body)
 |Some(NodeForall ty body)=>exprOpt2 TreeForall(denoteMemoryExpr N L names levels lists m rest ty)(denoteMemoryExpr N L names levels lists m rest body)
 |Some(NodeLet ty value body)=>exprOpt3 TreeLet(denoteMemoryExpr N L names levels lists m rest ty)
   (denoteMemoryExpr N L names levels lists m rest value)(denoteMemoryExpr N L names levels lists m rest body)
 |Some(NodeLit lit)=>Some(TreeLit lit)
 |Some(NodeProj n i value)=>exprOpt2(fun name target=>TreeProj name(Z.to_nat(U i))target)
   (names n)(denoteMemoryExpr N L names levels lists m rest value)
 end end.
Theorem expr_memory_readback N L names levels lists graph m:
 ExprObserved graph m->forall fuel h,
 denoteMemoryExpr N L names levels lists m fuel h=denoteExpr N L names levels lists graph fuel h.
Proof.
 intros Obs fuel;induction fuel as[|fuel IH];intro h;[reflexivity|].
 cbn[denoteMemoryExpr denoteExpr];rewrite(expr_view_readback graph m h Obs).
 destruct(exprView graph h)as[node|];[destruct node|];repeat rewrite IH;reflexivity.
Qed.
End AguaLArenaExprMemoryReadback.
Print Assumptions AguaLArenaExprMemoryReadback.expr_memory_readback.
