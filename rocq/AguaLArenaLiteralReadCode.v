(** Exact shared literal record matcher. Discriminator 0 is natural limbs;
    discriminator 1 is string pool words. Both execute the real limbs_eq. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Unset Implicit Arguments.
Module AguaLArenaLiteralReadCode.
Definition exactLiteralMatch kind eqName:=FunDecl 5 7
 (Seq(Assign 5(Binary BMul(Var 1)(Const(W 4))))
 (Seq(Ite(Compare Ne(Ld64T 2(Var 0)(Var 5))(Const kind))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld64T 2(Var 0)(Binary BAdd(Var 5)(Const(W 3))))(Var 4))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld64T 2(Var 0)(Binary BAdd(Var 5)(Const(W 2))))(Var 3))(Return[Const(W 0)])Skip)
 (Seq(Call[6%nat]eqName[Ld64T 2(Var 0)(Binary BAdd(Var 5)(Const(W 1)));Var 2;Var 3])(Return[Var 6])))))).
End AguaLArenaLiteralReadCode.
