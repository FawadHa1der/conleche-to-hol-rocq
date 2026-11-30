(** Exact original parameter-case helpers of level comparison. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelCasesCode.
Definition levelCasesAtCompare:=Seq(Call[6%nat]"lv_leq"[Var 0;Var 6;Var 7;Var 4])(Return[Var 6]).
Definition levelCasesAtRight:=Seq(Call[7%nat]"lv_subsimp"[Var 3;Var 1;Var 5])levelCasesAtCompare.
Definition levelCasesAtBody:=Seq(Call[6%nat]"lv_subsimp"[Var 2;Var 1;Var 5])levelCasesAtRight.
Definition exactLevelCasesAt:=FunDecl 6 8 levelCasesAtBody.
Definition levelCasesSuccCompare:=Seq(Call[6%nat]"lv_cases_at"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5])(Return[Var 6]).
Definition levelCasesSuccAllocate:=Seq(Call[5%nat]"lh_mk"[Const(W 1);Var 5;Const(W 0)])levelCasesSuccCompare.
Definition levelCasesParameterAllocate:=Seq(Call[5%nat]"lh_mk"[Const(W 4);Var 1;Const(W 0)])levelCasesSuccAllocate.
Definition levelCasesZeroCompare:=Seq(Call[6%nat]"lv_cases_at"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5])
 (Seq(Ite(Compare Ne(Var 6)(Const(W 2)))(Return[Var 6])Skip)levelCasesParameterAllocate).
Definition levelCasesBody:=Seq(Call[5%nat]"lh_mk"[Const(W 0);Const(W 0);Const(W 0)])levelCasesZeroCompare.
Definition exactLevelCases:=FunDecl 5 7 levelCasesBody.
End AguaLLevelCasesCode.
