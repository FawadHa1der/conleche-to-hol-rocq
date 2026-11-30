(** Exact original imax comparison helpers and their distinct branches. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelIMaxCode.
Definition levelIMaxRightCompare:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 1;Var 10;Var 3])(Return[Var 10]).
Definition levelIMaxRightNested:=Seq(Call[10%nat]"lv_dist1"[Var 5;Var 9;Var 6])levelIMaxRightCompare.
Definition levelIMaxRightMaximum:=Seq(Call[10%nat]"lv_dist2"[Var 5;Var 8;Var 9])levelIMaxRightCompare.
Definition levelIMaxRightBranch:=Seq(Call[7%nat;8%nat;9%nat]"lv_node"[Var 6])
 (Seq(Ite(Compare Eq(Var 7)(Const(W 3)))levelIMaxRightNested Skip)(Ite(Compare Eq(Var 7)(Const(W 2)))levelIMaxRightMaximum Skip)).
Definition levelIMaxRightBody:=Seq(Call[4%nat;5%nat;6%nat]"lv_node"[Var 2])
 (Seq(Ite(Compare Eq(Var 4)(Const(W 3)))levelIMaxRightBranch Skip)(Return[Const(W 0)])).
Definition exactLevelIMaxRight:=FunDecl 4 11 levelIMaxRightBody.
Definition levelIMaxLeftCompare:=Seq(Call[10%nat]"lv_leq"[Var 0;Var 10;Var 2;Var 3])(Return[Var 10]).
Definition levelIMaxLeftNested:=Seq(Call[10%nat]"lv_dist1"[Var 5;Var 9;Var 6])levelIMaxLeftCompare.
Definition levelIMaxLeftMaximum:=Seq(Call[10%nat]"lv_dist2"[Var 5;Var 8;Var 9])levelIMaxLeftCompare.
Definition levelIMaxLeftBranch:=Seq(Call[7%nat;8%nat;9%nat]"lv_node"[Var 6])
 (Seq(Ite(Compare Eq(Var 7)(Const(W 3)))levelIMaxLeftNested Skip)(Ite(Compare Eq(Var 7)(Const(W 2)))levelIMaxLeftMaximum Skip)).
Definition levelIMaxLeftFallback:=Seq(Call[10%nat]"lv_imax_r"[Var 0;Var 1;Var 2;Var 3])(Return[Var 10]).
Definition levelIMaxLeftBody:=Seq(Call[4%nat;5%nat;6%nat]"lv_node"[Var 1])
 (Seq(Ite(Compare Eq(Var 4)(Const(W 3)))levelIMaxLeftBranch Skip)levelIMaxLeftFallback).
Definition exactLevelIMaxLeft:=FunDecl 4 11 levelIMaxLeftBody.
Definition levelIMaxCasesCall:=Seq(Call[13%nat]"lv_cases"[Var 0;Var 11;Var 1;Var 2;Var 3])(Return[Var 13]).
Definition levelIMaxFirstCases:=Seq(Call[10%nat;11%nat;12%nat]"lv_node"[Var 6])(Ite(Compare Eq(Var 10)(Const(W 4)))levelIMaxCasesCall Skip).
Definition levelIMaxSecondCases:=Seq(Call[10%nat;11%nat;12%nat]"lv_node"[Var 9])(Ite(Compare Eq(Var 10)(Const(W 4)))levelIMaxCasesCall Skip).
Definition levelIMaxFallback:=Seq(Call[13%nat]"lv_imax_l"[Var 0;Var 1;Var 2;Var 3])(Return[Var 13]).
Definition levelIMaxRightNode:=Seq(Call[7%nat;8%nat;9%nat]"lv_node"[Var 2])
 (Seq(Ite(Compare Eq(Var 7)(Const(W 3)))levelIMaxSecondCases Skip)levelIMaxFallback).
Definition levelIMaxBody:=Seq(Call[4%nat;5%nat;6%nat]"lv_node"[Var 1])
 (Seq(Ite(Compare Eq(Var 4)(Const(W 3)))levelIMaxFirstCases Skip)levelIMaxRightNode).
Definition exactLevelIMax:=FunDecl 4 14 levelIMaxBody.
End AguaLLevelIMaxCode.
