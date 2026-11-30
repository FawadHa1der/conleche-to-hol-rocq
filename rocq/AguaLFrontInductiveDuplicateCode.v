(** Exact original constructor-name membership and duplicate scans. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveDuplicateCode.
Definition iflContainsBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Ld64 71(Binary BAdd(Var 0)(Var 3)))(Var 2))(Return[Const(W 1)])Skip)
 (Seq(Call[4%nat]"ifl_contains"[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Var 4]))).
Definition exactIflContains:=FunDecl 4 5 iflContainsBody.
Definition iflNodupBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 1)])Skip)
 (Seq(Call[3%nat]"ifl_contains"[Var 0;Var 1;Ld64 71(Binary BAdd(Var 0)(Var 2));Binary BAdd(Var 2)(Const(W 1))])
 (Seq(Ite(Compare Ne(Var 3)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Call[4%nat]"ifl_nodup"[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 4])))).
Definition exactIflNodup:=FunDecl 3 5 iflNodupBody.
End AguaLFrontInductiveDuplicateCode.
