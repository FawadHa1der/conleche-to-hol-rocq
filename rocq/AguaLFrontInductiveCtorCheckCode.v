(** Exact original single-constructor validation, split only at its existing
    lookup, optional-owner, and expression/telescope continuation boundaries. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorCheckCode.
Definition viCtorFinish:=
 Seq(Call[12%nat]"expr_get"[Ld64 70(Binary BAdd(Var 10)(Const(W 2)))])
 (Seq(Call[11%nat]"ind_pi_tele_len"[Var 4;Var 12])
 (Seq(Ite(Compare Ne(Binary BAdd(Var 3)(Ld64 70(Binary BAdd(Var 10)(Const(W 4)))))(Var 11))
 (Stop(Const(W 181)))Skip)(Return[Var 10]))).
Definition viCtorOwner:=
 Ite(Compare Ne(Ld64 70(Binary BAdd(Var 10)(Const(W 8))))(Const(W 0)))
 (Seq(Call[11%nat]"name_get"[Ld64 70(Binary BAdd(Var 10)(Const(W 9)))])
 (Ite(Compare Ne(Var 11)(Var 2))(Stop(Const(W 177)))Skip))Skip.
Definition viCtorIndex:=
 Ite(Compare Ne(Ld64 70(Binary BAdd(Var 10)(Const(W 6))))(Const(W 0)))
 (Ite(Compare Ne(Ld64 70(Binary BAdd(Var 10)(Const(W 7))))(Var 1))(Stop(Const(W 173)))Skip)Skip.
Definition viCtorBody:=
 Seq(Call[8%nat;9%nat]"ifl_find_last"[Var 5;Var 0;Var 6])
 (Seq(Ite(Compare Eq(Var 8)(Const(W 0)))(Stop(Const(W 161)))Skip)
 (Seq(Assign 10(Binary BAdd(Var 7)(Binary BMul(Const(W 10))(Var 9))))
 (Seq viCtorIndex(Seq viCtorOwner viCtorFinish)))).
Definition exactViCtor:=FunDecl 8 13 viCtorBody.
End AguaLFrontInductiveCtorCheckCode.
