(** Exact emitted scan_quoted_nat. This scanner validates the quoted digit
    interval; its caller separately performs the bounded numeric read. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontQuotedNatCode.
Definition quotedNatFail:=Return[Const(W 0)].
Definition quotedNatQuote slot:=CAnd(Compare Ult(Var slot)(Len8 243))
 (Compare Eq(Ld8 243(Var slot))(Const(W 34))).
Definition quotedNatTail:=Seq
 (Ite(Compare Eq(Var 1)(Binary BAdd(Var 0)(Const(W 1))))quotedNatFail Skip)
 (Seq(Ite(quotedNatQuote 1)(Return[Binary BAdd(Var 1)(Const(W 1))])Skip)quotedNatFail).
Definition quotedNatBody digitsName:=Seq(Ite(quotedNatQuote 0)
 (Seq(Call[1%nat]digitsName[Binary BAdd(Var 0)(Const(W 1))])quotedNatTail)Skip)quotedNatFail.
Definition exactQuotedNat digitsName:=FunDecl 1 2(quotedNatBody digitsName).
Definition quoteAt m index:=(U index<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 34).
Definition quotedNatValue m index:=if quoteAt m index then
 let ending:=skipValue m decimalClasses(add index(W 1))in
 if eqb ending(add index(W 1))then W 0 else
 if quoteAt m ending then add ending(W 1)else W 0 else W 0.
End AguaLFrontQuotedNatCode.
