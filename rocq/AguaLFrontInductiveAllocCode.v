(** Exact original shared declaration-payload allocator. Its two capacity
    guards precede the count write; returned addresses begin after the header. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveAllocCode.
Definition inductiveAllocBody:=
 Seq(Ite(Compare Eq(Len64 68)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Assign 1(Binary BAdd(Ld64 68(Const(W 0)))(Const(W 1))))
 (Seq(Ite(Compare Ult(Len64 68)(Var 1))(Stop(Const(W 556)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64 68)(Var 1))(Var 0))(Stop(Const(W 556)))Skip)
 (Seq(St64 68(Const(W 0))(Binary BAdd(Binary BSub(Var 1)(Const(W 1)))(Var 0)))
 (Return[Var 1]))))).
Definition exactInductiveAlloc:=FunDecl 1 2 inductiveAllocBody.
Definition inductiveAllocBase top:=add top(W 1).
Definition inductiveAllocTop top size:=add(sub(inductiveAllocBase top)(W 1))size.
Definition inductiveAllocMemory m top size:=set64 m(tier0 68)(W 0)(inductiveAllocTop top size).
End AguaLFrontInductiveAllocCode.
