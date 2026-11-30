(** Exact original inductive validator, including every actual map call,
    duplicate/count rejection and final validator-tail result. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveValidationCode.
Definition viValidateTail:=Seq(Call[13%nat]"vi_tail"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Var 9;Var 10])(Return[Var 13;Var 6]).
Definition viValidateCount:=Seq(Ite(Compare Ne(Var 11)(Var 3))(Stop(Const(W 505)))Skip)viValidateTail.
Definition viValidateDuplicate:=Seq(Ite(Compare Eq(Var 12)(Const(W 0)))(Stop(Const(W 213)))Skip)viValidateCount.
Definition viValidateNodup:=Seq(Call[12%nat]"ifl_nodup"[Var 9;Var 11;Const(W 0)])viValidateDuplicate.
Definition viValidateCtors:=Seq(Call[10%nat;12%nat]"vi_map"[Var 2;Var 3;Const(W 10);Const(W 0);Const(W 0)])viValidateNodup.
Definition viValidateListed:=Seq(Call[9%nat;11%nat]"vi_listed"[Var 0;Var 1])viValidateCtors.
Definition viValidateTypes:=Seq(Call[8%nat;11%nat]"vi_map"[Var 0;Var 1;Const(W 11);Const(W 2);Const(W 1)])viValidateListed.
Definition viValidateNames:=Seq(Call[7%nat;11%nat]"vi_map"[Var 0;Var 1;Const(W 11);Const(W 0);Const(W 0)])viValidateTypes.
Definition viValidateParams:=Seq(Call[6%nat]"vi_nparams"[Var 0;Var 1])viValidateNames.
Definition viValidateBody:=Seq(Call[12%nat]"vi_unsafe"[Var 0;Var 1;Const(W 0)])viValidateParams.
Definition exactValidateInd:=FunDecl 6 14 viValidateBody.
End AguaLFrontInductiveValidationCode.
