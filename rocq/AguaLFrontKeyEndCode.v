(** Actual optimized key_end with its exact 256-byte stop table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontEscapeRun.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontKeyEndCode.
Definition keyBodyByte n:=negb(Nat.eqb n 34||Nat.eqb n 92||Nat.ltb n 32).
Definition keyClasses:=skipClasses keyBodyByte.
Definition keyEndBody :=
 Seq(Ite(Compare Ule(Len8 243)(Var 0))(Return[Const(W 0)])Skip)
 (Seq(Scan8 0(ArrBytes 243)(Var 0)(Len8 243)keyClasses)
 (Seq(Ite(Compare Ult(Var 0)(Len8 243))
   (Ite(Compare Eq(Ld8 243(Var 0))(Const(W 34)))(Return[Var 0])Skip)Skip)
   (Return[Const(W 0)]))).
Definition exactKeyEnd:=FunDecl 1 2 keyEndBody.
Definition keyEndValue m index:=
 if U(len8 m 243)<=?U index then W 0 else
 let ending:=escapeScan m keyClasses(len8 m 243)index in
 if U ending<?U(len8 m 243) then
 if UB(getD(B 0)(bytes m 243)(U ending))=?34 then ending else W 0
 else W 0.
End AguaLFrontKeyEndCode.
