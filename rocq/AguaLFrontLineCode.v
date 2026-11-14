(** Exact staged front_line syntax, split only at real sequence boundaries. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineCode.
Definition frontLineApply declName recName exprName :=
 Ite(Compare Eq(Var 4)(Const(W 0)))
  (Call[1%nat]declName[Binary BAdd(Var 3)(Const(W 1))])
  (Ite(Compare Ule(Var 4)(Const(W 7)))
   (Call[1%nat]recName[Var 4;Var 5;Var 6;Var 7;Var 8])
   (Call[1%nat]exprName[Var 4;Var 5;Var 6;Var 7;Var 8])).
Definition frontLineFinish declName recName exprName :=
 Seq(frontLineApply declName recName exprName)(Return[Const(W 1);Var 2]).
Definition frontLineEnd declName recName exprName :=
 Seq(Ite(CAnd(Compare Ult(Var 10)(Len8 243))(Compare Eq(Ld8 243(Var 10))(Const(W 10))))
  (Assign 2(Binary BAdd(Var 10)(Const(W 1))))
  (Ite(Compare Ule(Len8 243)(Var 10))(Assign 2(Const(W 0)))(Return[Const(W 0);Const(W 0)])))
  (frontLineFinish declName recName exprName).
Definition frontLineAfterRecord skipName declName recName exprName :=
 Seq(Ite(Compare Eq(Var 9)(Const(W 0)))(Return[Const(W 0);Const(W 0)])Skip)
  (Seq(Call[10%nat]skipName[Var 9])(frontLineEnd declName recName exprName)).
Definition frontLineRecords skipName lineName declName recName exprName :=
 Seq(Call[9%nat;4%nat;5%nat;6%nat;7%nat;8%nat]lineName[Binary BAdd(Var 3)(Const(W 1))])
  (frontLineAfterRecord skipName declName recName exprName).
Definition frontLineBody skipName lineName declName recName exprName :=
 Seq(Call[3%nat]skipName[Var 0])
 (Seq(Ite(CAnd(Compare Ult(Var 3)(Len8 243))(Compare Eq(Ld8 243(Var 3))(Const(W 10))))
  (Return[Const(W 1);Binary BAdd(Var 3)(Const(W 1))])Skip)
 (Seq(Ite(Compare Ule(Len8 243)(Var 3))(Return[Const(W 1);Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld8 243(Var 3))(Const(W 123)))(Return[Const(W 0);Const(W 0)])Skip)
  (frontLineRecords skipName lineName declName recName exprName)))).
Definition exactFrontLine skipName lineName declName recName exprName :=
 FunDecl 1 11(frontLineBody skipName lineName declName recName exprName).
End AguaLFrontLineCode.
