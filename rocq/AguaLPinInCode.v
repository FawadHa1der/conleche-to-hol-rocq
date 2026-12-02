(** Literal reserved-name range scan used by declaration installation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinInCode.
Definition pinInBody:=
 Seq(Ite(Compare Eq(Ld64 128(Const(W 0)))(Const(W 0)))(Stop(Const(W 588)))Skip)
 (Seq(Ite(Compare Ule(Var 2)(Var 1))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Ld64 128(Var 1))(Var 0))(Return[Const(W 1)])Skip)
 (Seq(Call[3%nat]"pin_in"[Var 0;Binary BAdd(Var 1)(Const(W 1));Var 2])(Return[Var 3])))).
Definition exactPinIn:=FunDecl 3 4 pinInBody.
End AguaLPinInCode.
