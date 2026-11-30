(** Exact original distribution helpers used by the level comparison. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelDistributionCode.
Definition levelDist1Maximum:=Seq(Call[3%nat]"lh_mk"[Const(W 2);Var 3;Var 2])(Return[Var 3]).
Definition levelDist1Body:=Seq(Call[3%nat]"lh_mk"[Const(W 3);Var 0;Var 1])levelDist1Maximum.
Definition exactLevelDist1:=FunDecl 3 4 levelDist1Body.
Definition levelDist2Simplify:=Seq(Call[3%nat]"lv_simp"[Var 3])(Return[Var 3]).
Definition levelDist2Maximum:=Seq(Call[3%nat]"lh_mk"[Const(W 2);Var 3;Var 4])levelDist2Simplify.
Definition levelDist2Second:=Seq(Call[4%nat]"lh_mk"[Const(W 3);Var 0;Var 2])levelDist2Maximum.
Definition levelDist2Body:=Seq(Call[3%nat]"lh_mk"[Const(W 3);Var 0;Var 1])levelDist2Second.
Definition exactLevelDist2:=FunDecl 3 5 levelDist2Body.
End AguaLLevelDistributionCode.
