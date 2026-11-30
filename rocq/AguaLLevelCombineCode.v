(** Exact original universe-level combining routine. Its recursive branch
    factors two successors; all allocation is the checked lh_mk call. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCombineCode.
Definition levelCombineSuccessors:=
 Seq(Call[8%nat]"lv_comb"[Var 3;Var 6])
 (Seq(Call[8%nat]"lh_mk"[Const(W 1);Var 8;Const(W 0)])(Return[Var 8])).
Definition levelCombineTail:=
 Seq(Ite(CAnd(Compare Eq(Var 2)(Const(W 1)))(Compare Eq(Var 5)(Const(W 1))))levelCombineSuccessors Skip)
 (Seq(Call[8%nat]"lh_mk"[Const(W 2);Var 0;Var 1])(Return[Var 8])).
Definition levelCombineRight:=
 Seq(Call[5%nat;6%nat;7%nat]"lv_node"[Var 1])
 (Seq(Ite(Compare Eq(Var 5)(Const(W 0)))(Return[Var 0])Skip)levelCombineTail).
Definition levelCombineBody:=
 Seq(Call[2%nat;3%nat;4%nat]"lv_node"[Var 0])
 (Seq(Ite(Compare Eq(Var 2)(Const(W 0)))(Return[Var 1])Skip)levelCombineRight).
Definition exactLevelCombine:=FunDecl 2 9 levelCombineBody.
End AguaLLevelCombineCode.
