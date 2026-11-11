From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedPushCode.
Definition columnPackedPushHead ra sa ca cap col tail :=
  Seq (Assign 4 (Ld64 1 (Binary BAdd (Const ca) (Var 0))))
    (Seq (Ite (Compare Ule (Const cap) (Var 4)) (Stop (Const (W 0))) Skip)
      (Seq (Ite (COr (Compare Ule (Len64T ra (Var 0)) (Var 4)) (Compare Ule (Len64T col (Var 0)) (Var 4))) (Stop (Const (W 560))) Skip)
        (Seq (Assign 5 (Var 4)) (Seq (Assign 12 (Ld64T sa (Var 0) (Const (W 0)))) tail)))).
Definition columnPackedPushSlot sa :=
  Seq (Assign 14 (Binary BAdd (Ld64T sa (Var 0) (Const (W 1))) (Const (W 2))))
    (Seq (St64T sa (Var 0) (Binary BAdd (Var 14) (Binary BMul (Var 3) (Const (W 2))))
      (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 4)) (Const (W 1))))
      (St64T sa (Var 0) (Binary BAdd (Binary BAdd (Var 14) (Binary BMul (Var 3) (Const (W 2)))) (Const (W 1))) (Var 13))).
Definition packedKeyExpr := Binary BOr (Var 1) (Binary BShl (Var 2) (Const (W 32))).
Definition columnPackedPushInsert ra sa ca tail :=
  Seq (St64T ra (Var 0) (Var 5) packedKeyExpr)
    (Seq (Assign 13 packedKeyExpr)
      (Seq (columnPackedPushSlot sa)
        (Seq (St64 1 (Binary BAdd (Const ca) (Binary BAnd (Var 0) (Const (W 1))))
          (Binary BAdd (Var 4) (Const (W 1)))) tail))).
Definition columnPackedGrowCondition :=
  Compare Ult (Binary BMul (Binary BAdd (Var 12) (Const (W 8))) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 4) (Const (W 1))) (Const (W 4))).
Definition columnPackedWrite col := St64T col (Var 0) (Var 4) (Var 6).
Definition columnPackedPushBody ra sa ca cap col growth := columnPackedPushHead ra sa ca cap col
  (columnPackedPushInsert ra sa ca (Seq (columnPackedWrite col) (Seq (Ite columnPackedGrowCondition growth Skip) (Return [Var 4])))).
Definition exactColumnPackedPush ra sa ca cap col pre growth := FunDecl 4 34 (Seq pre (columnPackedPushBody ra sa ca cap col growth)).
End AguaLArenaColumnPackedPushCode.
