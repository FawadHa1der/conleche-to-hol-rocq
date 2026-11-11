From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushCode.
Definition columnWordPushHead ra sa ca col tail :=
  Seq (Assign 3 (Ld64 1 (Binary BAdd (Const ca) (Var 0))))
    (Seq (Ite (Compare Ule (Const (W 67108864)) (Var 3)) (Stop (Const (W 0))) Skip)
      (Seq (Ite (COr (Compare Ule (Len64T ra (Var 0)) (Var 3)) (Compare Ule (Len64T col (Var 0)) (Var 3))) (Stop (Const (W 560))) Skip)
        (Seq (Assign 4 (Var 3)) (Seq (Assign 10 (Ld64T sa (Var 0) (Const (W 0)))) tail)))).
Definition columnWordPushSlot sa :=
  Seq (Assign 12 (Binary BAdd (Ld64T sa (Var 0) (Const (W 1))) (Const (W 2))))
    (Seq (St64T sa (Var 0) (Binary BAdd (Var 12) (Binary BMul (Var 2) (Const (W 2))))
      (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 3)) (Const (W 1))))
      (St64T sa (Var 0) (Binary BAdd (Binary BAdd (Var 12) (Binary BMul (Var 2) (Const (W 2)))) (Const (W 1))) (Var 11))).
Definition columnWordPushInsert ra sa ca tail :=
  Seq (St64T ra (Var 0) (Var 4) (Var 1))
    (Seq (Assign 11 (Var 1))
      (Seq (columnWordPushSlot sa)
        (Seq (St64 1 (Binary BAdd (Const ca) (Binary BAnd (Var 0) (Const (W 1))))
          (Binary BAdd (Var 3) (Const (W 1)))) tail))).
Definition columnWordGrowCondition :=
  Compare Ult (Binary BMul (Binary BAdd (Var 10) (Const (W 8))) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 3) (Const (W 1))) (Const (W 4))).
Definition columnWordWrite col := St64T col (Var 0) (Var 3) (Var 5).
Definition columnWordPushBody ra sa ca col growth := columnWordPushHead ra sa ca col
  (columnWordPushInsert ra sa ca (Seq (columnWordWrite col) (Seq (Ite columnWordGrowCondition growth Skip) (Return [Var 3])))).
Definition exactColumnWordPush ra sa ca col pre growth := FunDecl 3 31 (Seq pre (columnWordPushBody ra sa ca col growth)).
End AguaLArenaColumnWordPushCode.
