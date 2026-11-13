(** Exact source string-name frontend sequence, before optimization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStringCode.
Definition frontStringBody getName freshName internName putName :=
  Seq (Call [4%nat] getName [Var 1])
  (Seq (Call [5%nat] freshName [Var 0])
  (Seq (Call [6%nat] internName [Var 4;Var 2;Var 3])
  (Seq (Ite (Compare Ule (Const(W 4294967296)) (Var 6)) (Stop(Const(W 0))) Skip)
  (Seq (Call [5%nat] putName [Var 0;Var 6]) (Return [Const(W 0)]))))).
Definition exactFrontString getName freshName internName putName :=
  FunDecl 4 7 (frontStringBody getName freshName internName putName).
End AguaLFrontStringCode.
