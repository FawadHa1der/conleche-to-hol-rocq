(** Exact staged sub_val: four specialized field readers and the ordinary
    numeric-field fallback. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSubValCode.
Definition subValBody binderName boolName listName stringName slotName :=
 Seq(Ite(Compare Eq(Var 1)(Const(W 5)))(Seq(Call[3%nat]binderName[Var 2])(Return[Var 3]))Skip)
 (Seq(Ite(Compare Eq(Var 1)(Const(W 37)))
  (Seq(Call[4%nat;5%nat;3%nat]boolName[Var 2])
  (Seq(Ite(Compare Eq(Var 4)(Const(W 0)))(Return[Const(W 0)])Skip)(Return[Var 3])))Skip)
 (Seq(Ite(Compare Eq(Var 1)(Const(W 64)))(Seq(Call[3%nat;5%nat]listName[Var 2])(Return[Var 3]))Skip)
 (Seq(Ite(Compare Eq(Var 1)(Const(W 56)))(Seq(Call[3%nat]stringName[Var 2])(Return[Var 3]))Skip)
 (Seq(Call[3%nat]slotName[Var 0;Var 2])(Return[Var 3]))))).
Definition exactSubVal binderName boolName listName stringName slotName :=
 FunDecl 3 6(subValBody binderName boolName listName stringName slotName).
Definition ordinarySubKey key :=
 negb(eqb key(W 5)) && negb(eqb key(W 37)) && negb(eqb key(W 64)) && negb(eqb key(W 56)).
End AguaLFrontSubValCode.
