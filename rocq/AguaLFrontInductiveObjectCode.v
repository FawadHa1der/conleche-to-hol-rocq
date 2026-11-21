(** Exact original inductive object parser: source members, close/error
    tags, real field calls, progress guard and cursor/comma-state updates. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveObjectCode.
Definition indObjectTail:=
 Seq(Ite(Compare Eq(Var 4)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Eq(Var 4)(Const(W 1)))(Return[Binary BAdd(Var 5)(Const(W 1))])Skip)
 (Seq(Call[8%nat]"ind_member"[Var 1;Var 2;Var 5;Var 6;Var 7])
 (Seq(Ite(Compare Ule(Var 8)(Var 5))(Stop(Const(W 0)))Skip)
 (Seq(Assign 0(Var 8))(Assign 3(Const(W 0))))))).
Definition indObjectIteration:=Seq(Call[4%nat;5%nat;3%nat;6%nat;7%nat]"next_member"[Var 0;Var 3])indObjectTail.
Definition indObjectLoop:=While(Compare Eq(Const(W 0))(Const(W 0)))indObjectIteration.
Definition indObjectBody:=Seq(Assign 0(Binary BAdd(Var 0)(Const(W 1))))
 (Seq(Assign 3(Const(W 1)))(Seq indObjectLoop(Return[Const(W 0)]))).
Definition exactIndObject:=FunDecl 3 9 indObjectBody.
End AguaLFrontInductiveObjectCode.
