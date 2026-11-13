(** Exact full-width numeric-name push syntax: two record words, FNV
    fingerprint, checked capacity and the original fingerprint growth block. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushCode.
Definition numberPushHead tail :=
  Seq (Assign 4 (Ld64 1 (Binary BAdd (Const (W 38)) (Var 0))))
    (Seq (Ite (Compare Ule (Const (W 67108864)) (Var 4)) (Stop (Const (W 0))) Skip)
      (Seq (Ite (Compare Ule (Binary BShr (Len64T 37 (Var 0)) (Const (W 1))) (Var 4)) (Stop (Const (W 560))) Skip)
        (Seq (Assign 5 (Binary BMul (Var 4) (Const (W 2))))
          (Seq (Assign 7 (Ld64T 38 (Var 0) (Const (W 0)))) tail)))).
Definition numberPushHash := Seq (Assign 20 (Var 1)) (Seq (Assign 21 (Var 2))
  (Seq (Assign 22 (fnvPairExpr (Var 20) (Var 21))) (Assign 8 (Var 22)))).
Definition numberPushSlot :=
  Seq (Assign 9 (Binary BAdd (Ld64T 38 (Var 0) (Const (W 1))) (Const (W 2))))
    (Seq (St64T 38 (Var 0) (Binary BAdd (Var 9) (Binary BMul (Var 3) (Const (W 2))))
      (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 4)) (Const (W 1))))
      (St64T 38 (Var 0) (Binary BAdd (Binary BAdd (Var 9) (Binary BMul (Var 3) (Const (W 2)))) (Const (W 1))) (Var 8))).
Definition numberPushInsert tail := Seq (St64T 37 (Var 0) (Var 5) (Var 1))
  (Seq (St64T 37 (Var 0) (Binary BAdd (Var 5) (Const (W 1))) (Var 2))
    (Seq numberPushHash (Seq numberPushSlot
      (Seq (St64 1 (Binary BAdd (Const (W 38)) (Binary BAnd (Var 0) (Const (W 1))))
        (Binary BAdd (Var 4) (Const (W 1)))) tail)))).
Definition numberGrowCondition :=
  Compare Ult (Binary BMul (Binary BAdd (Var 7) (Const (W 8))) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 4) (Const (W 1))) (Const (W 4))).
Definition numberPushBody growth := numberPushHead
  (numberPushInsert (Seq (Ite numberGrowCondition growth Skip) (Return [Var 4]))).
Definition exactNumberPush growth := FunDecl 4 29 (numberPushBody growth).
Definition completeNumberPush := exactNumberPush (mapS (lvF 5) (growCode 38 Fingerprint)).
End AguaLArenaNumberPushCode.
