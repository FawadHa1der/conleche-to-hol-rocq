(** Exact four-way level-line frontend source, before optimization. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLevelCode.
Definition frontLevelUnary getName internName :=
  Seq (Call [4%nat] getName [Var 2]) (Call [6%nat] internName [Var 4]).
Definition frontLevelBinary getName internName :=
  Seq (Call [4%nat] getName [Var 2])
    (Seq (Call [5%nat] getName [Var 3]) (Call [6%nat] internName [Var 4;Var 5])).
Definition frontLevelChoose nameGet levelGet succName maxName imaxName paramName :=
  Ite (Compare Eq (Var 1) (Const(W 1))) (frontLevelUnary levelGet succName)
  (Ite (Compare Eq (Var 1) (Const(W 2))) (frontLevelBinary levelGet maxName)
  (Ite (Compare Eq (Var 1) (Const(W 3))) (frontLevelBinary levelGet imaxName)
  (Ite (Compare Eq (Var 1) (Const(W 4))) (frontLevelUnary nameGet paramName) (Stop(Const(W 0)))))).
Definition frontLevelFinish putName :=
  Seq (Ite (Compare Ule (Const(W 4294967296)) (Var 6)) (Stop(Const(W 0))) Skip)
    (Seq (Call [7%nat] putName [Var 0;Var 6]) (Return [Const(W 0)])).
Definition frontLevelBody freshName nameGet levelGet succName maxName imaxName paramName putName :=
  Seq (Call [7%nat] freshName [Var 0])
    (Seq (frontLevelChoose nameGet levelGet succName maxName imaxName paramName) (frontLevelFinish putName)).
Definition exactFrontLevel freshName nameGet levelGet succName maxName imaxName paramName putName :=
  FunDecl 4 8 (frontLevelBody freshName nameGet levelGet succName maxName imaxName paramName putName).
End AguaLFrontLevelCode.
