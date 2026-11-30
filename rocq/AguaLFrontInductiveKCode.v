(** The exact original expected-K branch and its allocation/comparison tail. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveKCode.
Definition viKDecision:=
 Seq(Ite(CAnd(Compare Eq(Ld64 70(Binary BAdd(Var 10)(Const(W 4))))(Const(W 0)))
            (Compare Eq(Var 11)(Const(W 2))))(Return[Const(W 2)])Skip)(Return[Const(W 1)]).
Definition viKCompare:=Seq(Call[11%nat]"lv_equiv"[Var 7;Var 9])viKDecision.
Definition viKAllocate:=Seq(Call[9%nat]"lh_mk"[Const(W 0);Const(W 0);Const(W 0)])viKCompare.
Definition viKReset:=Seq(St64 1(Const(W 192))(Const(W 0)))viKAllocate.
Definition viKSort:=Seq(Ite(Compare Ne(Var 6)(Const(W 2)))(Return[Const(W 0)])Skip)
 (Seq(Assign 10(Ld64 71(Var 3)))viKReset).
Definition viKView:=Seq(Call[6%nat;7%nat;8%nat;9%nat]"e_view"[Var 5])viKSort.
Definition viKPi:=Seq(Call[5%nat]"pi_result_d"[Var 4;Ld64 71(Var 2)])viKView.
Definition viKBody:=Seq(Ite(Compare Ne(Var 1)(Const(W 1)))(Return[Const(W 1)])Skip)
 (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Var 0)(Const(W 4))))(Const(W 1)))(Return[Const(W 1)])Skip)viKPi).
Definition exactViK:=FunDecl 5 12 viKBody.
End AguaLFrontInductiveKCode.
