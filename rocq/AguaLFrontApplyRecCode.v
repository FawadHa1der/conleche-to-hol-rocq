(** Exact staged apply_rec dispatch and its real long-number error code. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyRecCode.
Definition applyRecNone := W 18446744073709551615.
Definition applyRecLong := W 580.
Definition applyRecTail numName levelName :=
 Seq(Ite(CAnd(Compare Eq(Var 3)(Const applyRecNone))
   (COr(Compare Eq(Var 0)(Const(W 2)))(COr(Compare Eq(Var 0)(Const(W 4)))(Compare Eq(Var 0)(Const(W 5))))))
   (Stop(Const applyRecLong))Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 2)))
   (Seq(Call[5%nat]numName[Var 1;Var 2;Var 3])(Return[Const(W 0)]))Skip)
   (Seq(Call[5%nat]levelName[Var 1;Binary BSub(Var 0)(Const(W 2));Var 2;Var 3])(Return[Const(W 0)]))).
Definition applyRecBody strName numName levelName :=
 Seq(Ite(Compare Eq(Var 0)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 7)))(Return[Const(W 0)])Skip)
 (Seq(Ite(COr(Compare Eq(Var 1)(Const applyRecNone))(Compare Eq(Var 2)(Const applyRecNone)))
   (Stop(Const applyRecLong))Skip)
 (Seq(Ite(Compare Eq(Var 0)(Const(W 1)))
   (Seq(Call[5%nat]strName[Var 1;Var 2;Var 3;Var 4])(Return[Const(W 0)]))Skip)
   (applyRecTail numName levelName)))).
Definition exactApplyRec strName numName levelName := FunDecl 5 6(applyRecBody strName numName levelName).
End AguaLFrontApplyRecCode.
