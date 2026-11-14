(** Exact actual numeric-field slot validation before read_nat. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontNumEndCode.
Import ListNotations X64Words AguaL AguaLFrontNumEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSlotNatCode.
Definition slotNatBody numName:=Seq(Call[2%nat]numName[Var 1])
 (Seq(Ite(Compare Eq(Var 2)(Var 1))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ult(Var 0)(Var 2))(Return[Var 2])Skip)(Return[Const(W 0)]))).
Definition exactSlotNat numName:=FunDecl 2 3(slotNatBody numName).
Definition slotNatValue m key index:=let ending:=numEndValue m index in
 if U ending=?U index then W 0 else if U key<?U ending then ending else W 0.
End AguaLFrontSlotNatCode.
