(** Exact decimal boundary helper, including leading-zero rejection. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumEndCode.
Definition numEndBody digitsName:=Seq(Call[1%nat]digitsName[Var 0])
 (Ite(Compare Eq(Var 1)(Var 0))(Return[Var 0])
  (Ite(CAnd(Compare Eq(Ld8 243(Var 0))(Const(W 48)))
    (Compare Ne(Var 1)(Binary BAdd(Var 0)(Const(W 1)))))
    (Return[Var 0])(Return[Var 1]))).
Definition exactNumEnd digitsName:=FunDecl 1 2(numEndBody digitsName).
Definition numEndValue m index:=let ending:=skipValue m decimalClasses index in
 if U ending=?U index then index else
 if (UB(getD(B 0)(bytes m 243)(U index))=?48)&&negb(U ending=?U(add index(W 1)))then index else ending.
End AguaLFrontNumEndCode.
