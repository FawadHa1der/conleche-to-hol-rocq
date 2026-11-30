(** Exact original nested constructor-ordering scans and physical result
    allocation. The selected constructor pointer is written at its source index. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveOrderCode.
Definition viOrderInBody:=
 Seq(Ite(Compare Ule(Ld64 70(Binary BAdd(Var 7)(Const(W 4))))(Var 9))(Return[Var 10])Skip)
 (Seq(Call[11%nat]"vi_ctor"[Ld64 71(Binary BAdd(Var 0)(Var 10));Var 9;Var 8;Var 5;Var 4;Var 1;Var 3;Var 2])
 (Seq(St64 71(Binary BAdd(Var 6)(Var 10))(Var 11))
 (Seq(Call[12%nat]"vi_order_in"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Binary BAdd(Var 9)(Const(W 1));Binary BAdd(Var 10)(Const(W 1))])
 (Return[Var 12])))).
Definition exactViOrderIn:=FunDecl 11 13 viOrderInBody.
Definition viOrderGoBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 10))(Return[Const(W 0)])Skip)
 (Seq(Call[12%nat]"vi_order_in"[Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 10));Ld64 71(Binary BAdd(Var 2)(Var 10));Const(W 0);Var 11])
 (Seq(Call[13%nat]"vi_order_go"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Binary BAdd(Var 10)(Const(W 1));Var 12])
 (Return[Const(W 0)]))).
Definition exactViOrderGo:=FunDecl 12 14 viOrderGoBody.
Definition viOrderBody:=Seq(Call[9%nat]"ifl_alloc"[Var 6])
 (Seq(Call[10%nat]"vi_order_go"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Const(W 0);Const(W 0)])(Return[Var 9])).
Definition exactViOrder:=FunDecl 9 11 viOrderBody.
End AguaLFrontInductiveOrderCode.
