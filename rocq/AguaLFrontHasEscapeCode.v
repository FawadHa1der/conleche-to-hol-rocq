(** Exact has_escape helper emitted by pinned ConAgua Scan/Leaves.lean.
    Its optimized scan uses the same literal backslash class as str_put_esc. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeRun.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHasEscapeCode.
Definition hasEscapeBody classes :=
  Seq(Ite(Compare Ult(Len8 243)(Var 1))(Assign 1(Len8 243))Skip)
  (Seq(Ite(Compare Ule(Var 1)(Var 0))(Return[Const(W 0)])Skip)
  (Seq(Scan8 0(ArrBytes 243)(Var 0)(Var 1)classes)
  (Seq(Ite(Compare Ult(Var 0)(Var 1))(Return[Const(W 1)])Skip)(Return[Const(W 0)])))).
Definition exactHasEscape classes:=FunDecl 2 2(hasEscapeBody classes).
Definition hasEscapeEnd m ending:=if U(len8 m 243)<?U ending then len8 m 243 else ending.
Definition hasEscapeValue m classes index ending:=
  let e:=hasEscapeEnd m ending in
  if U e<=?U index then W 0 else if U(escapeScan m classes e index)<?U e then W 1 else W 0.
End AguaLFrontHasEscapeCode.
