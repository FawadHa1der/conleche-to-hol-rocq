(** Exact original Boolean field reader: reader kind 2 stores the Boolean,
    while the block-level unsafe field (kind 8) is parsed and discarded. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductiveFieldPutCode.
Import ListNotations X64Words AguaL AguaLFrontInductiveFieldPutCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBoolCode.
Definition indBoolBody:=
 Seq(Call[5;6;7]%nat"scan_bool"[Var 2])
 (Seq(Ite(Compare Eq(Var 5)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Eq(Var 3)(Const(W 2)))(Call[5]%nat"fld_put"[Var 0;Var 1;Var 4;Var 6])Skip)
 (Return[Var 7]))).
Definition exactIndBool:=FunDecl 5 8 indBoolBody.
Definition indBoolMemory m kind base reader offset(flag:bool):=
 if eqb reader(W 2)then indFieldMemory m kind base offset(if flag then W 1 else W 0)else m.
End AguaLFrontInductiveBoolCode.
