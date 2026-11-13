(** Exact source numeric-name frontend sequence, before optimization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNumberCode.
Definition frontNumberBody getName freshName internName putName :=
  Seq (Call [3%nat] getName [Var 1])
  (Seq (Call [4%nat] freshName [Var 0])
  (Seq (Call [5%nat] internName [Var 3;Var 2])
  (Seq (Ite (Compare Ule (Const(W 4294967296)) (Var 5)) (Stop(Const(W 0))) Skip)
  (Seq (Call [4%nat] putName [Var 0;Var 5]) (Return [Const(W 0)]))))).
Definition exactFrontNumber getName freshName internName putName :=
  FunDecl 3 6 (frontNumberBody getName freshName internName putName).
End AguaLFrontNumberCode.
