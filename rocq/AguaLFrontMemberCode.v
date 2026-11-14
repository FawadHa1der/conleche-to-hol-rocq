(** Exact staged next_member scanner: whitespace and comma transitions,
    closing brace, and the three real key/value/classification calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontKeyEndCode
 AguaLFrontValueAtCode AguaLFrontKeyDispatchCode AguaLFrontKeyGroups.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMemberCode.
Definition memberError := [W 0;W 0;W 0;W 0;W 0].
Definition memberFail := Return [Const(W 0);Const(W 0);Const(W 0);Const(W 0);Const(W 0)].
Definition memberClassify classifyName := Seq
 (Call [5%nat] classifyName [Var 0;Binary BSub(Var 3)(Binary BAdd(Var 0)(Const(W 1)))])
 (Return [Const(W 2);Var 0;Var 1;Var 5;Var 4]).
Definition memberValue valueName classifyName := Seq (Call [4%nat] valueName [Var 0;Var 3])
 (Seq (Ite(Compare Eq(Var 4)(Var 0))memberFail Skip)(memberClassify classifyName)).
Definition memberKey keyName valueName classifyName := Seq
 (Call [3%nat] keyName [Binary BAdd(Var 0)(Const(W 1))])
 (Seq(Ite(Compare Eq(Var 3)(Const(W 0)))memberFail Skip)(memberValue valueName classifyName)).
Definition memberQuote keyName valueName classifyName := Seq
 (Ite(Compare Eq(Var 1)(Const(W 0)))memberFail Skip)(memberKey keyName valueName classifyName).
Definition memberWhitespace := COr (Compare Eq(Var 2)(Const(W 32)))
 (COr(Compare Eq(Var 2)(Const(W 9)))(Compare Eq(Var 2)(Const(W 13)))).
Definition memberIncrement := Assign 0(Binary BAdd(Var 0)(Const(W 1))).
Definition memberComma := Seq(Ite(Compare Ne(Var 1)(Const(W 0)))memberFail Skip)
 (Seq memberIncrement(Assign 1(Const(W 1)))).
Definition memberBody keyName valueName classifyName := Seq(Assign 2(Ld8 243(Var 0)))
 (Ite memberWhitespace memberIncrement
 (Ite(Compare Eq(Var 2)(Const(W 125))) (Return[Const(W 1);Var 0;Var 1;Const(W 0);Const(W 0)])
 (Ite(Compare Eq(Var 2)(Const(W 44)))memberComma
 (Ite(Compare Eq(Var 2)(Const(W 34)))(memberQuote keyName valueName classifyName)memberFail)))).
Definition memberLoop keyName valueName classifyName :=
 While(Compare Ult(Var 0)(Len8 243))(memberBody keyName valueName classifyName).
Definition exactNextMember keyName valueName classifyName := FunDecl 2 6
 (Seq(memberLoop keyName valueName classifyName)memberFail).
Definition memberQuoteValue m index want :=
 if eqb want(W 0) then memberError else
 let ending:=keyEndValue m(add index(W 1))in
 if eqb ending(W 0) then memberError else
 let value:=valueAtValue m index ending in
 if eqb value index then memberError else
 [W 2;index;want;keyAtValue frontKeyGroups m index(sub ending(add index(W 1)));value].
Inductive memberStep := MemberDone : list word -> memberStep | MemberMore : word -> word -> memberStep.
Definition memberNext m index want : memberStep :=
 if U index<?U(len8 m 243) then
 let c:=W(UB(getD(B 0)(bytes m 243)(U index)))in
 if eqb c(W 32)||(eqb c(W 9)||eqb c(W 13)) then MemberMore(add index(W 1))want else
 if eqb c(W 125) then MemberDone[W 1;index;want;W 0;W 0] else
 if eqb c(W 44) then if negb(eqb want(W 0)) then MemberDone memberError else MemberMore(add index(W 1))(W 1) else
 if eqb c(W 34) then MemberDone(memberQuoteValue m index want) else MemberDone memberError
 else MemberDone memberError.
Fixpoint memberFuel fuel m index want : option(list word) := match fuel with
 | O=>None
 | Datatypes.S fuel=>match memberNext m index want with
   | MemberDone values=>Some values
   | MemberMore next want'=>memberFuel fuel m next want' end end.
Definition memberReturn q := match q with Returned values=>values | _=>memberError end.
End AguaLFrontMemberCode.
