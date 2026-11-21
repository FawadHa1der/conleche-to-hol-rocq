(** Exact original declaration-line application. Ordinary records are
    reparsed completely before their eight payload slots are applied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyDLineCode.
Definition applyDLineFinish:=Seq(Call[9%nat]"apply_decl"[Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8])(Return[Const(W 0)]).
Definition applyDLineKind:=Seq(Ite(Compare Eq(Var 1)(Const(W 25)))
 (Seq(Call[9%nat]"apply_ind"[Var 2])(Return[Const(W 0)]))Skip)applyDLineFinish.
Definition applyDLineTail:=Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Stop(Const(W 0)))Skip)applyDLineKind.
Definition applyDLineBody:=Seq(Call[1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat]"rec_decl_line"[Var 0])applyDLineTail.
Definition exactApplyDLine:=FunDecl 1 10 applyDLineBody.
End AguaLFrontApplyDLineCode.
