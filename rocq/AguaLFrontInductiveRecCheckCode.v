(** Exact original recursor metadata checks and following name/index calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecCheckCode.
Definition recKWord expected:=match expected with None=>W 0|Some false=>W 1|Some true=>W 2 end.
Definition viRecChecks tail:=
 Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Var 0)(Const(W 8))))(Var 1))(Stop(Const(W 433)))Skip)
 (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Var 0)(Const(W 7))))(Var 2))(Stop(Const(W 429)))Skip)
 (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Var 0)(Const(W 6))))(Var 3))(Stop(Const(W 425)))Skip)
 (Seq(Ite(Compare Ne(Var 4)(Const(W 0)))
 (Ite(Compare Ne(Ld64 70(Binary BAdd(Var 0)(Const(W 4))))(Binary BSub(Var 4)(Const(W 1))))(Stop(Const(W 417)))Skip)Skip)tail))).
Definition viRecFinish:=
 Seq(Call[9%nat;10%nat]"name_rec_pre"[Var 8])
 (Seq(Ite(Compare Ne(Var 9)(Const(W 0)))
 (Call[11%nat]"vi_rec_idx"[Var 10;Ld64 70(Binary BAdd(Var 0)(Const(W 5)));Var 1;Var 2;Var 5;Var 6;Var 7;Const(W 0)])Skip)
 (Return[Const(W 0)])).
Definition viRecBody:=Seq(Call[8%nat]"name_get"[Ld64 70(Var 0)])(viRecChecks viRecFinish).
Definition exactViRec:=FunDecl 8 12 viRecBody.
End AguaLFrontInductiveRecCheckCode.
