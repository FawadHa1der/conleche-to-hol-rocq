(** The original apply_ind call chain: parse, validate, then install. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveApplyCode.
Definition applyIndInstall:=Seq(Call[9%nat]"install_ind_d"[Var 1;Var 2;Var 7;Var 4;Var 5;Var 6;Var 8])(Return[Const(W 0)]).
Definition applyIndValidate:=Seq(Call[7%nat;8%nat]"validate_ind_d"[Var 1;Var 2;Var 3;Var 4;Var 5;Var 6])applyIndInstall.
Definition applyIndBody:=Seq(Call[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat]"ind_fields"[Var 0])applyIndValidate.
Definition exactApplyInd:=FunDecl 1 10 applyIndBody.
End AguaLFrontInductiveApplyCode.
