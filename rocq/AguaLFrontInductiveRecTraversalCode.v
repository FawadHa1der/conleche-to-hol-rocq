(** Original recursor-array traversal and outer nested-type bypass. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecTraversalCode.
Definition viRecsGoBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 9))(Return[Const(W 0)])Skip)
 (Seq(Call[10%nat]"vi_rec"[Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 9));Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8])
 (Seq(Call[10%nat]"vi_recs_go"[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8;Binary BAdd(Var 9)(Const(W 1))])
 (Return[Const(W 0)]))).
Definition exactViRecsGo:=FunDecl 10 11 viRecsGoBody.
Definition viNestedBody:=
 Seq(Ite(Compare Ule(Var 1)(Var 2))(Return[Const(W 0)])Skip)
 (Seq(Ite(Compare Ne(Ld64 70(Binary BAdd(Binary BAdd(Var 0)(Binary BMul(Const(W 11))(Var 2)))(Const(W 9))))(Const(W 0)))
  (Return[Const(W 1)])Skip)
 (Seq(Call[3%nat]"vi_nested"[Var 0;Var 1;Binary BAdd(Var 2)(Const(W 1))])(Return[Var 3]))).
Definition exactViNested:=FunDecl 3 4 viNestedBody.
Definition viRecsBody:=
 Seq(Call[10%nat]"vi_nested"[Var 0;Var 1;Const(W 0)])
 (Seq(Ite(Compare Ne(Var 10)(Const(W 0)))(Return[Const(W 0)])Skip)
 (Seq(Call[10%nat]"vi_recs_go"[Var 2;Var 3;Var 4;Var 1;Var 5;Var 6;Var 7;Var 8;Var 9;Const(W 0)])
 (Return[Const(W 0)]))).
Definition exactViRecs:=FunDecl 10 11 viRecsBody.
End AguaLFrontInductiveRecTraversalCode.
