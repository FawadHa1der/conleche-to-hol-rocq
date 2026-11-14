(** Exact source apply_str, including both actual tagged-pool capacity guards. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontApplyStrCode.
Definition applyStrTier := Binary BShr(Var 5)(Const(W 40)).
Definition applyStrOffset := Binary BSub(Var 5)(Binary BShl applyStrTier(Const(W 40))).
Definition applyStrBody putName nstrName :=
  Seq(Ite(Compare Eq(Var 2)(Const(W 0)))(Stop(Const(W 0)))Skip)
  (Seq(Call[5%nat;6%nat]putName[Var 2;Var 3])
  (Seq(Ite(Compare Ult(Len64T 0 applyStrTier)applyStrOffset)(Stop(Const(W 0)))Skip)
  (Seq(Ite(Compare Ult(Binary BSub(Len64T 0 applyStrTier)applyStrOffset)(Var 6))(Stop(Const(W 0)))Skip)
  (Seq(Call[4%nat]nstrName[Var 0;Var 1;Var 5;Var 6])(Return[Const(W 0)]))))).
Definition exactApplyStr putName nstrName := FunDecl 4 7(applyStrBody putName nstrName).
End AguaLFrontApplyStrCode.
