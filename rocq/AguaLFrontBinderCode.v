(** Exact binder-info scanner and its ordered literal alternatives. The
    shared ROM also contains later hint strings; only its first four slices
    are used here. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontMatchCode AguaLFrontMatchTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontMatchCode AguaLFrontMatchTotal.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBinderCode.
Definition wordLiteralBytes:=map B[100;101;102;97;117;108;116;34;105;109;112;108;105;99;105;116;34;
 115;116;114;105;99;116;73;109;112;108;105;99;105;116;34;105;110;115;116;73;109;112;108;105;99;105;116;34;
 97;98;98;114;101;118;34;111;112;97;113;117;101;34].
Definition binderCases:list(Z*Z*Z):=[(0,8,9);(8,9,10);(17,15,16);(32,13,14)].
Fixpoint binderTries name cases:=match cases with
 |[]=>Return[Const(W 0)]
 |(offset,count,delta)::rest=>Seq(Call[1%nat]name[Binary BAdd(Var 0)(Const(W 1));Const(W offset);Const(W count)])
  (Seq(Ite(Compare Ne(Var 1)(Const(W 0)))(Return[Binary BAdd(Var 0)(Const(W delta))])Skip)(binderTries name rest))end.
Definition binderGuard:=CAnd(Compare Ult(Var 0)(Len8 243))(Compare Eq(Ld8 243(Var 0))(Const(W 34))).
Definition binderBody name:=Seq(Ite binderGuard(binderTries name binderCases)Skip)(Return[Const(W 0)]).
Definition exactBinder name:=FunDecl 1 2(binderBody name).
Fixpoint binderChoice m index cases:=match cases with
 |[]=>W 0
 |(offset,count,delta)::rest=>
 if negb(eqb(matchValue m wordLiteralBytes(add index(W 1))(W offset)(W count)(W 0))(W 0))then add index(W delta)
 else binderChoice m index rest end.
Definition binderValue m index:=if U index<?U(len8 m 243)then
 if eqb(W(UB(getD(B 0)(bytes m 243)(U index))))(W 34)then binderChoice m index binderCases else W 0 else W 0.
End AguaLFrontBinderCode.
