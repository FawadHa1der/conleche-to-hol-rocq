(** Exact emitted natural-list validator. Values are discarded; its return
    pair contains the ending cursor and number of elements. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontNumEndCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontNumEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatListCode.
Definition natListError:=[W 0;W 0].
Definition natListFail:=Return[Const(W 0);Const(W 0)].
Definition natListIncrement:=Assign 0(Binary BAdd(Var 0)(Const(W 1))).
Definition natListWhitespace:=COr(Compare Eq(Var 3)(Const(W 32)))
 (COr(Compare Eq(Var 3)(Const(W 9)))(Compare Eq(Var 3)(Const(W 13)))).
Definition natListDigits:=CAnd(Compare Ule(Const(W 48))(Var 3))(Compare Ule(Var 3)(Const(W 57))).
Definition natListClose:=Seq
 (Ite(CAnd(Compare Ne(Var 2)(Const(W 0)))(Compare Ne(Var 1)(Const(W 0))))natListFail Skip)
 (Return[Binary BAdd(Var 0)(Const(W 1));Var 1]).
Definition natListComma:=Seq(Ite(Compare Ne(Var 2)(Const(W 0)))natListFail Skip)
 (Seq natListIncrement(Assign 2(Const(W 1)))).
Definition natListNumber numName:=Seq(Ite(Compare Eq(Var 2)(Const(W 0)))natListFail Skip)
 (Seq(Call[4%nat]numName[Var 0])
 (Seq(Ite(Compare Eq(Var 4)(Var 0))natListFail Skip)
 (Seq(Assign 1(Binary BAdd(Var 1)(Const(W 1))))(Seq(Assign 0(Var 4))(Assign 2(Const(W 0))))))).
Definition natListBody numName:=Seq(Assign 3(Ld8 243(Var 0)))
 (Ite natListWhitespace natListIncrement
 (Ite(Compare Eq(Var 3)(Const(W 93)))natListClose
 (Ite(Compare Eq(Var 3)(Const(W 44)))natListComma
 (Ite natListDigits(natListNumber numName)natListFail)))).
Definition natListLoop numName:=While(Compare Ult(Var 0)(Len8 243))(natListBody numName).
Definition natListGuard:=CAnd(Compare Ult(Var 0)(Len8 243))(Compare Eq(Ld8 243(Var 0))(Const(W 91))).
Definition natListBodyEntry numName:=Seq
 (Ite natListGuard(Seq natListIncrement(Seq(Assign 2(Const(W 1)))(natListLoop numName)))Skip)natListFail.
Definition exactNatList numName:=FunDecl 1 5(natListBodyEntry numName).
Inductive natListStep:=NatListDone:list word->natListStep | NatListMore:word->word->word->natListStep.
Definition natListNumberNext m index count want:=
 if eqb want(W 0)then NatListDone natListError else
 let ending:=numEndValue m index in
 if eqb ending index then NatListDone natListError else NatListMore ending(add count(W 1))(W 0).
Definition natListNext m index count want:=
 if U index<?U(len8 m 243)then
 let c:=W(UB(getD(B 0)(bytes m 243)(U index)))in
 if eqb c(W 32)||(eqb c(W 9)||eqb c(W 13))then NatListMore(add index(W 1))count want else
 if eqb c(W 93)then NatListDone(if negb(eqb want(W 0))&&negb(eqb count(W 0))then natListError else[add index(W 1);count])else
 if eqb c(W 44)then if negb(eqb want(W 0))then NatListDone natListError else NatListMore(add index(W 1))count(W 1)else
 if (U(W 48)<=?U c)&&(U c<=?U(W 57))then natListNumberNext m index count want else NatListDone natListError
 else NatListDone natListError.
Fixpoint natListFuel fuel m index count want:=match fuel with
 |O=>None|Datatypes.S fuel=>match natListNext m index count want with
 |NatListDone values=>Some values|NatListMore next count' want'=>natListFuel fuel m next count' want' end end.
Definition natListReturn q:=match q with Returned values=>values|_=>natListError end.
Definition natListModel fuel m index:=
 if (U index<?U(len8 m 243))&&eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 91)
 then natListFuel fuel m(add index(W 1))(W 0)(W 1)else Some natListError.
End AguaLFrontNatListCode.
