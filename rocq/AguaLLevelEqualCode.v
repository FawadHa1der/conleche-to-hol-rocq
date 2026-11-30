(** Exact original structural level equality routine. The zero-comparison
    refinement uses its real same-handle shortcut and both node reads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEqualCode.
Definition levelEqualChildren:=
 Seq(Call[8%nat]"lv_eq"[Var 3;Var 6])
 (Seq(Ite(Compare Eq(Var 8)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Call[8%nat]"lv_eq"[Var 4;Var 7])(Return[Var 8]))).
Definition levelEqualNodes:=
 Seq(Call[2%nat;3%nat;4%nat]"lv_node"[Var 0])
 (Seq(Call[5%nat;6%nat;7%nat]"lv_node"[Var 1])
 (Seq(Ite(Compare Ne(Var 2)(Var 5))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Var 2)(Const(W 4)))(Return[CmpW Eq(Var 3)(Var 6)])Skip)levelEqualChildren))).
Definition levelEqualBody:=Seq(Ite(Compare Eq(Var 0)(Var 1))(Return[Const(W 1)])Skip)levelEqualNodes.
Definition exactLevelEqual:=FunDecl 2 9 levelEqualBody.
End AguaLLevelEqualCode.
