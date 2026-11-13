(** Exact full-width string-name push syntax: four record words, the passed FNV
    fingerprint, checked capacity and the original fingerprint growth block. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete.
Import ListNotations X64Words X64CompilerBin AguaL AguaLMapSource AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushCode.
Definition stringPushHead tail :=
  Seq (Assign 6 (Ld64 1 (Binary BAdd (Const (W 36)) (Var 0))))
    (Seq (Ite (Compare Ule (Const (W 67108864)) (Var 6)) (Stop (Const (W 0))) Skip)
      (Seq (Ite (Compare Ult (Len64T 35 (Var 0)) (Binary BMul (Binary BAdd (Var 6) (Const (W 1))) (Const (W 4)))) (Stop (Const (W 560))) Skip)
        (Seq (Assign 7 (Binary BMul (Var 6) (Const (W 4))))
          (Seq (Assign 9 (Ld64T 36 (Var 0) (Const (W 0)))) tail)))).
Definition stringPushHash := Assign 10 (Var 4).
Definition stringPushSlot :=
  Seq (Assign 11 (Binary BAdd (Ld64T 36 (Var 0) (Const (W 1))) (Const (W 2))))
    (Seq (St64T 36 (Var 0) (Binary BAdd (Var 11) (Binary BMul (Var 5) (Const (W 2))))
      (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 6)) (Const (W 1))))
      (St64T 36 (Var 0) (Binary BAdd (Binary BAdd (Var 11) (Binary BMul (Var 5) (Const (W 2)))) (Const (W 1))) (Var 10))).
Definition stringPushInsert tail := Seq (St64T 35 (Var 0) (Var 7) (Var 1))
  (Seq (St64T 35 (Var 0) (Binary BAdd (Var 7) (Const (W 1))) (Var 2))
    (Seq (St64T 35 (Var 0) (Binary BAdd (Var 7) (Const (W 2))) (Var 3))
      (Seq (St64T 35 (Var 0) (Binary BAdd (Var 7) (Const (W 3))) (Var 4))
        (Seq stringPushHash (Seq stringPushSlot
          (Seq (St64 1 (Binary BAdd (Const (W 36)) (Binary BAnd (Var 0) (Const (W 1))))
            (Binary BAdd (Var 6) (Const (W 1)))) tail)))))).
Definition stringGrowCondition :=
  Compare Ult (Binary BMul (Binary BAdd (Var 9) (Const (W 8))) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 6) (Const (W 1))) (Const (W 4))).
Definition stringPushBody growth := stringPushHead
  (stringPushInsert (Seq (Ite stringGrowCondition growth Skip) (Return [Var 6]))).
Definition exactStringPush growth := FunDecl 6 32 (stringPushBody growth).
Definition completeStringPush := exactStringPush (mapS (lvF 7) (growCode 36 Fingerprint)).
End AguaLArenaStringPushCode.
