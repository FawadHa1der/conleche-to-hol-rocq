(** Exact original fixed-width dispatch for the five inductive object kinds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveSizeCode.
Definition indSizeBody:=
 Seq(Ite(COr(Compare Eq(Var 0)(Const(W 0)))(Compare Eq(Var 0)(Const(W 2))))(Return[Const(W 11)])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 1)))(Return[Const(W 10)])Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 3)))(Return[Const(W 3)])Skip)(Return[Const(W 6)]))).
Definition exactIndSize:=FunDecl 1 1 indSizeBody.
Definition indSizeValue kind:=
 if eqb kind(W 0)||eqb kind(W 2)then W 11 else if eqb kind(W 1)then W 10 else if eqb kind(W 3)then W 3 else W 6.
End AguaLFrontInductiveSizeCode.
