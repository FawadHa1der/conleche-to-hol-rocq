(** Exact original control-counter summation and validator fuel calculation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLStoreFuelCode.
Definition controlSumBody:=Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Call[2%nat]"ctl_sum"[Binary BAdd(Var 0)(Const(W 1));Binary BSub(Var 1)(Const(W 1))])
 (Return[Binary BAdd(Ld64 1(Var 0))(Var 2)])).
Definition exactControlSum:=FunDecl 2 3 controlSumBody.
Definition storeFuelBody:=Seq(Call[0%nat]"ctl_sum"[Const(W 2);Const(W 4)])
 (Seq(Call[1%nat]"ctl_sum"[Const(W 16);Const(W 8)])
 (Seq(Call[2%nat]"ctl_sum"[Const(W 26);Const(W 8)])
 (Return[Binary BAdd(Binary BAdd(Binary BAdd(Var 0)(Var 1))(Var 2))(Const(W 1))]))).
Definition exactStoreFuel:=FunDecl 0 3 storeFuelBody.
Fixpoint controlSum m start(count:nat):word:=match count with
 |O=>W 0|Datatypes.S n=>add(readWord m(tier0 1)start)(controlSum m(add start(W 1))n)end.
Definition storeFuel m:=add(add(add(controlSum m(W 2)4)(controlSum m(W 16)8))(controlSum m(W 26)8))(W 1).
End AguaLStoreFuelCode.
