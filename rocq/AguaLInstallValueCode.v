(** Source-only draft of the actual install_value body, including the
    theorem-specific omission of value guards and the returned view/group. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallValueCode.
Definition ivGuard guardName:=Ite(Compare Ne(Var 3)(Const(W 1)))
 (Call[5%nat]guardName[Var 1;Binary BAdd(Var 4)(Const(W 1));
  Ld64 136(Binary BAdd(Var 4)(Const(W 5)))])Skip.
Definition ivTail pushName groupName:=
 Seq(Call[6%nat]pushName[Var 1;Var 4])
 (Seq(Call[7%nat]groupName[Var 4;Var 3])(Return[Var 6;Var 7])).
Definition ivBody ciName headerName guardName pushName groupName:=
 Seq(Call[4%nat]ciName[Var 0;Var 2])
 (Seq(Call[5%nat]headerName[Var 1;Binary BAdd(Var 4)(Const(W 1))])
 (Seq(ivGuard guardName)(ivTail pushName groupName))).
Definition ivFunction ciName headerName guardName pushName groupName:=
 FunDecl 4 8(ivBody ciName headerName guardName pushName groupName).
End AguaLInstallValueCode.
