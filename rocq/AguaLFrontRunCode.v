(** Exact front_run syntax: initialization, line counter, failure, EOF and
    strict cursor progress guards. The actual line function remains a call. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRunCode.
Definition frontRunIteration lineName:=
 Seq(Call[1%nat;2%nat]lineName[Var 0])
 (Seq(Assign 3(Binary BAdd(Var 3)(Const(W 1))))
 (Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Return[Var 3])Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ule(Var 2)(Var 0))(Return[Var 3])Skip)(Assign 0(Var 2)))))).
Definition frontRunLoop lineName:=While(Compare Ult(Var 0)(Len8 243))(frontRunIteration lineName).
Definition frontRunTail lineName:=Seq(frontRunLoop lineName)(Return[Const(W 0)]).
Definition frontRunBody initName lineName:=Seq(Call[1%nat]initName[])(frontRunTail lineName).
Definition exactFrontRun initName lineName:=FunDecl 0 4(frontRunBody initName lineName).
End AguaLFrontRunCode.
