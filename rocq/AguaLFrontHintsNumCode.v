(** Exact emitted numeric tail of a regular reducibility-hints object. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontSkipCode AguaLFrontNumEndCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHintsNumCode.
Definition hintsNumFail:=Return[Const(W 0)].
Definition hintsNumTail:=Seq(Ite(CAnd(Compare Ult(Var 2)(Len8 243))
 (Compare Eq(Ld8 243(Var 2))(Const(W 125))))(Return[Binary BAdd(Var 2)(Const(W 1))])Skip)hintsNumFail.
Definition hintsNumBody numName skipName:=Seq(Call[1%nat]numName[Var 0])
 (Seq(Ite(Compare Eq(Var 1)(Var 0))hintsNumFail Skip)
 (Seq(Call[2%nat]skipName[Var 1])hintsNumTail)).
Definition exactHintsNum numName skipName:=FunDecl 1 3(hintsNumBody numName skipName).
Definition hintsNumEnd m index:=if(U index<?U(len8 m 243))&&
 eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 125)then add index(W 1)else W 0.
Definition hintsNumValue m index:=let ending:=numEndValue m index in
 if eqb ending index then W 0 else hintsNumEnd m(skipValue m whitespaceClasses ending).
Definition hintsNumState s:=let ending:=numEndValue(heap s)(locals s 0%nat)in
 let ready:=setLoc s 1 ending in if eqb ending(locals s 0%nat)then ready else
 setLoc ready 2(skipValue(heap s)whitespaceClasses ending).
End AguaLFrontHintsNumCode.
