(** Exact original ordinary declaration application and its physical row
    ordering. Definitions, theorems and opaque declarations load a value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyDeclCode.
Definition declHasValue kind:=(U kind=?2)||(U kind=?3)||(U kind=?4).
Definition applyDeclCondition:=COr(Compare Eq(Var 12)(Const(W 2)))
 (COr(Compare Eq(Var 12)(Const(W 3)))(Compare Eq(Var 12)(Const(W 4)))).
Definition applyDeclFinish declPush:=Seq(Call[15%nat]declPush
 [Var 12;Var 8;Var 10;Var 11;Var 9;Var 14;Var 13;Var 6])(Return[Const(W 0)]).
Definition applyDeclValue exprGet declPush:=Seq
 (Ite applyDeclCondition(Call[14%nat]exprGet[Var 4])(Assign 14(Const(W 0))))(applyDeclFinish declPush).
Definition applyDeclTail kind exprGet declPush:=Seq(Call[12%nat;13%nat]kind[Var 0;Var 5;Var 6;Var 7])
 (applyDeclValue exprGet declPush).
Definition applyDeclBody cv kind exprGet declPush:=Seq(Call[8%nat;9%nat;10%nat;11%nat]cv[Var 1;Var 2;Var 3])
 (applyDeclTail kind exprGet declPush).
Definition exactApplyDecl cv kind exprGet declPush:=FunDecl 8 16(applyDeclBody cv kind exprGet declPush).
End AguaLFrontApplyDeclCode.
