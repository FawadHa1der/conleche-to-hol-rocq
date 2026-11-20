(** Exact constant-node builder: actual name lookup, source level-list
    loading, list interning and checked constant construction. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeConstCode.
Definition nodeConstFinish constName:=
 Seq(Ite(Compare Ule(Const(W 4294967296))(Var 5))(Stop(Const(W 0)))Skip)
 (Seq(Call[6%nat]constName[Var 2;Var 5])(Return[Var 6])).
Definition nodeConstBody nameGet listPut listIntern constName:=
 Seq(Call[2%nat]nameGet[Var 0])
 (Seq(Call[3%nat;4%nat]listPut[Var 1])
 (Seq(Call[5%nat]listIntern[Var 3;Var 4])(nodeConstFinish constName))).
Definition exactNodeConst nameGet listPut listIntern constName:=FunDecl 2 7(nodeConstBody nameGet listPut listIntern constName).
End AguaLFrontNodeConstCode.
