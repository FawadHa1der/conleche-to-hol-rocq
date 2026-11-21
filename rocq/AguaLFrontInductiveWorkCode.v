(** Exact original parameterized inductive workspace allocator. Its two capacity
    guards precede the count write; returned addresses begin after the header. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveWorkCode.
Definition workAllocBody array:=
 Seq(Ite(Compare Eq(Len64 array)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Assign 1(Binary BAdd(Ld64 array(Const(W 0)))(Const(W 1))))
 (Seq(Ite(Compare Ult(Len64 array)(Var 1))(Stop(Const(W 556)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64 array)(Var 1))(Var 0))(Stop(Const(W 556)))Skip)
 (Seq(St64 array(Const(W 0))(Binary BAdd(Binary BSub(Var 1)(Const(W 1)))(Var 0)))
 (Return[Var 1]))))).
Definition exactWorkAlloc array:=FunDecl 1 2(workAllocBody array).
Definition workAllocBase top:=add top(W 1).
Definition workAllocTop top size:=add(sub(workAllocBase top)(W 1))size.
Definition workAllocMemory m array top size:=set64 m(tier0 array)(W 0)(workAllocTop top size).
Definition WorkSmall m array:=Z.of_nat(List.length(words m(tier0 array)))<wordModulus.
Definition WorkReady m array:=WorkSmall m array/\U(readWord m(tier0 array)(W 0))<Z.of_nat(List.length(words m(tier0 array))).
Definition WorkPrefix m final array top:=forall i,0<U i<=U top->readWord final(tier0 array)i=readWord m(tier0 array)i.
End AguaLFrontInductiveWorkCode.
