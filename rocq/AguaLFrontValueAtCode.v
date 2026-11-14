(** Actual value_at: colon validation and two real whitespace scanner calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontValueAtCode.
Definition valueAtBody skipName:=
 Seq(Call[2%nat]skipName[Binary BAdd(Var 1)(Const(W 1))])
 (Seq(Ite(CAnd(Compare Ult(Var 2)(Len8 243))(Compare Eq(Ld8 243(Var 2))(Const(W 58))))
  (Seq(Call[3%nat]skipName[Binary BAdd(Var 2)(Const(W 1))])(Return[Var 3]))Skip)
  (Return[Var 0])).
Definition exactValueAt skipName:=FunDecl 2 4(valueAtBody skipName).
Definition valueAtValue m index ending:=let p:=skipValue m whitespaceClasses(add ending(W 1))in
 if (U p<?U(len8 m 243))&&(UB(getD(B 0)(bytes m 243)(U p))=?58)
 then skipValue m whitespaceClasses(add p(W 1))else index.
End AguaLFrontValueAtCode.
