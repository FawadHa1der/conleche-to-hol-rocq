(** Exact branch structure of the pinned utf8_char input decoder. It reads
    the physical byte array and returns the decoded word and byte count. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharCode.
Definition utf8CharBad:=Return[Const(W 0);Const(W 0)].
Definition utf8CharAt n:=Binary BAdd(Var 0)(Const(W n)).
Definition utf8CharGuard n:=Ite(Compare Ule(Var 1)(utf8CharAt n))utf8CharBad Skip.
Definition utf8CharLoad slot offset:=Assign slot(Ld8 243(utf8CharAt offset)).
Definition utf8ContinuationBad slot:=COr(Compare Ult(Var slot)(Const(W 128)))(Compare Ule(Const(W 192))(Var slot)).
Definition utf8Char3Bad:=COr(Compare Ult(Var 3)(Const(W 128)))
  (COr(Compare Ule(Const(W 192))(Var 3))(utf8ContinuationBad 4)).
Definition utf8Char4Bad:=COr(Compare Ult(Var 3)(Const(W 128)))
  (COr(Compare Ule(Const(W 192))(Var 3))(COr(Compare Ult(Var 4)(Const(W 128)))
  (COr(Compare Ule(Const(W 192))(Var 4))(utf8ContinuationBad 5)))).
Definition utf8Mask slot mask:=Binary BAnd(Var slot)(Const(W mask)).
Definition utf8Shift slot mask amount:=Binary BShl(utf8Mask slot mask)(Const(W amount)).
Definition utf8Char2Value:=Binary BOr(utf8Shift 2 31 6)(utf8Mask 3 63).
Definition utf8Char3Value:=Binary BOr(Binary BOr(utf8Shift 2 15 12)(utf8Shift 3 63 6))(utf8Mask 4 63).
Definition utf8Char4Value:=Binary BOr(Binary BOr(Binary BOr(utf8Shift 2 7 18)(utf8Shift 3 63 12))(utf8Shift 4 63 6))(utf8Mask 5 63).
Definition utf8Char2Body:=Seq(utf8CharGuard 1)(Seq(utf8CharLoad 3 1)
  (Seq(Ite(utf8ContinuationBad 3)utf8CharBad Skip)(Return[utf8Char2Value;Const(W 2)]))).
Definition utf8Char3Body:=Seq(utf8CharGuard 2)(Seq(utf8CharLoad 3 1)(Seq(utf8CharLoad 4 2)
  (Seq(Ite utf8Char3Bad utf8CharBad Skip)
  (Seq(Assign 6 utf8Char3Value)
  (Seq(Ite(COr(Compare Ult(Var 6)(Const(W 2048)))
    (CAnd(Compare Ule(Const(W 55296))(Var 6))(Compare Ult(Var 6)(Const(W 57344)))))utf8CharBad Skip)
    (Return[Var 6;Const(W 3)])))))).
Definition utf8Char4Body:=Seq(utf8CharGuard 3)(Seq(utf8CharLoad 3 1)(Seq(utf8CharLoad 4 2)(Seq(utf8CharLoad 5 3)
  (Seq(Ite utf8Char4Bad utf8CharBad Skip)
  (Seq(Assign 6 utf8Char4Value)
  (Seq(Ite(COr(Compare Ult(Var 6)(Const(W 65536)))(Compare Ult(Const(W 1114111))(Var 6)))utf8CharBad Skip)
    (Return[Var 6;Const(W 4)]))))))).
Definition utf8CharBody:=Seq(Assign 2(Ld8 243(Var 0)))
  (Seq(Ite(Compare Ult(Var 2)(Const(W 128)))(Return[Var 2;Const(W 1)])Skip)
  (Seq(Ite(Compare Ult(Var 2)(Const(W 194)))utf8CharBad Skip)
  (Seq(Ite(Compare Ult(Var 2)(Const(W 224)))utf8Char2Body Skip)
  (Seq(Ite(Compare Ult(Var 2)(Const(W 240)))utf8Char3Body Skip)
  (Seq(Ite(Compare Ult(Var 2)(Const(W 245)))utf8Char4Body Skip)utf8CharBad))))).
Definition exactUtf8Char:=FunDecl 2 7 utf8CharBody.
End AguaLFrontUtf8CharCode.
