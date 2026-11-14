(** Actual scan-based whitespace and decimal-digit leaf functions.
    Tables are represented as all 256 concrete byte entries. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontEscapeRun.
Import ListNotations X64Words AguaL AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSkipCode.
Definition skipClasses (p:nat->bool):=map(fun n=>if p n then B 0 else B 1)(seq 0 256).
Definition whitespaceByte n:=Nat.eqb n 32||Nat.eqb n 9||Nat.eqb n 13.
Definition decimalByte n:=Nat.leb 48 n&&Nat.leb n 57.
Definition whitespaceClasses:=skipClasses whitespaceByte.
Definition decimalClasses:=skipClasses decimalByte.
Definition skipBody classes:=
  Seq(Ite(Compare Ult(Var 0)(Len8 243))
    (Scan8 0(ArrBytes 243)(Var 0)(Len8 243)classes)Skip)(Return[Var 0]).
Definition exactSkip classes:=FunDecl 1 1(skipBody classes).
Definition skipValue m classes index:=if U index<?U(len8 m 243)
  then escapeScan m classes(len8 m 243)index else index.
End AguaLFrontSkipCode.
