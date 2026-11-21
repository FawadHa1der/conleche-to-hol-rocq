(** Exact original ind_fields reset, six-word allocation, block parser and
    physical return-word loads, in their original source order. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFieldsCode.
Definition indFieldsReturn:=Return[Ld64 70(Var 1);Ld64 70(Binary BAdd(Var 1)(Const(W 1)));
 Ld64 70(Binary BAdd(Var 1)(Const(W 2)));Ld64 70(Binary BAdd(Var 1)(Const(W 3)));
 Ld64 70(Binary BAdd(Var 1)(Const(W 4)));Ld64 70(Binary BAdd(Var 1)(Const(W 5)))].
Definition indFieldsBody:=Seq(Call[2%nat]"if_reset"[])
 (Seq(Call[1%nat]"ifr_alloc"[Const(W 6)])(Seq(Call[2%nat]"ind_obj"[Var 0;Const(W 4);Var 1])indFieldsReturn)).
Definition exactIndFields:=FunDecl 1 3 indFieldsBody.
End AguaLFrontInductiveFieldsCode.
