From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushCode.
Definition wordPushHead ra sa ca tail :=
  Seq (Assign 3 (Ld64 1 (Binary BAdd (Const ca) (Var 0))))
    (Seq (Ite (Compare Ule (Const (W 67108864)) (Var 3)) (Stop (Const (W 0))) Skip)
      (Seq (Ite (Compare Ule (Len64T ra (Var 0)) (Var 3)) (Stop (Const (W 560))) Skip)
        (Seq (Assign 4 (Var 3)) (Seq (Assign 6 (Ld64T sa (Var 0) (Const (W 0)))) tail)))).
Definition wordPushSlot sa :=
  Seq (Assign 8 (Binary BAdd (Ld64T sa (Var 0) (Const (W 1))) (Const (W 2))))
    (Seq (St64T sa (Var 0) (Binary BAdd (Var 8) (Binary BMul (Var 2) (Const (W 2))))
      (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 3)) (Const (W 1))))
      (St64T sa (Var 0) (Binary BAdd (Binary BAdd (Var 8) (Binary BMul (Var 2) (Const (W 2)))) (Const (W 1))) (Var 7))).
Definition wordPushInsert ra sa ca tail :=
  Seq (St64T ra (Var 0) (Var 4) (Var 1))
    (Seq (Assign 7 (Var 1))
      (Seq (wordPushSlot sa)
        (Seq (St64 1 (Binary BAdd (Const ca) (Binary BAnd (Var 0) (Const (W 1))))
          (Binary BAdd (Var 3) (Const (W 1)))) tail))).
Definition wordGrowCondition :=
  Compare Ult (Binary BMul (Binary BAdd (Var 6) (Const (W 8))) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 3) (Const (W 1))) (Const (W 4))).
Definition wordPushBody ra sa ca growth := wordPushHead ra sa ca
  (wordPushInsert ra sa ca (Seq (Ite wordGrowCondition growth Skip) (Return [Var 3]))).
Definition exactWordPush ra sa ca growth := FunDecl 3 27 (wordPushBody ra sa ca growth).
End AguaLArenaWordPushCode.
