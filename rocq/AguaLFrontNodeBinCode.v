(** Exact actual node_bin: two real expression-table reads, then the real
    app/lambda/forall constructor selected by the parsed expression tag. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeBinCode.
Definition nodeBinSelect appName lamName forallName:=
 Ite(Compare Eq(Var 0)(Const(W 10)))(Call[5%nat]appName[Var 3;Var 4])
 (Ite(Compare Eq(Var 0)(Const(W 11)))(Call[5%nat]lamName[Var 3;Var 4])
 (Call[5%nat]forallName[Var 3;Var 4])).
Definition nodeBinTail appName lamName forallName:=
 Seq(nodeBinSelect appName lamName forallName)(Return[Var 5]).
Definition nodeBinBody getName appName lamName forallName:=
 Seq(Call[3%nat]getName[Var 1])
 (Seq(Call[4%nat]getName[Var 2])(nodeBinTail appName lamName forallName)).
Definition exactNodeBin getName appName lamName forallName:=FunDecl 3 6(nodeBinBody getName appName lamName forallName).
End AguaLFrontNodeBinCode.
