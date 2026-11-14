(** Exact emitted rec_nat_list, the payload reader used only after the
    separate list validator. Its permissive separator traversal is retained. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontRecNatCode.
Definition recNatFail:=Return[Const(W 0);Const(W 0);Const(W 0)].
Definition recNatIncrement:=Assign 0(Binary BAdd(Var 0)(Const(W 1))).
Definition recNatDigits:=CAnd(Compare Ule(Const(W 48))(Var 4))(Compare Ule(Var 4)(Const(W 57))).
Definition recNatSave:=Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Assign 2(Var 6))Skip)
 (Seq(Ite(Compare Eq(Var 1)(Const(W 1)))(Assign 3(Var 6))Skip)
 (Seq(Assign 1(Binary BAdd(Var 1)(Const(W 1))))(Assign 0(Var 5)))).
Definition recNatNumber numName readName:=Seq(Call[5%nat]numName[Var 0])
 (Seq(Ite(Compare Ule(Var 5)(Var 0))recNatFail Skip)
 (Seq(Call[6%nat]readName[Var 0;Var 5])recNatSave)).
Definition recNatBody numName readName:=Seq(Ite(Compare Ule(Len8 243)(Var 0))recNatFail Skip)
 (Seq(Assign 4(Ld8 243(Var 0)))
 (Seq(Ite(Compare Eq(Var 4)(Const(W 93)))(Return[Binary BAdd(Var 0)(Const(W 1));Var 2;Var 3])Skip)
 (Ite recNatDigits(recNatNumber numName readName)recNatIncrement))).
Definition recNatLoop numName readName:=While(Compare Eq(Const(W 0))(Const(W 0)))(recNatBody numName readName).
Definition recNatEntry numName readName:=Seq recNatIncrement(Seq(recNatLoop numName readName)recNatFail).
Definition exactRecNatList numName readName:=FunDecl 1 7(recNatEntry numName readName).
Definition recNatSaved s:=
 let first:=if eqb(locals s 1%nat)(W 0)then setLoc s 2(locals s 6%nat)else s in
 let second:=if eqb(locals first 1%nat)(W 1)then setLoc first 3(locals first 6%nat)else first in
 setLoc(setLoc second 1(add(locals second 1%nat)(W 1)))0(locals second 5%nat).
End AguaLFrontRecNatCode.
