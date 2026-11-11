(** Exact zero/nanon push template. The real growth body is an argument;
    its guard is proved false for a missing nullary node, not replaced. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryPushCode.
Definition nullaryPushHead ra sa ca tail :=
  Seq (Assign 2 (Ld64 1 (Binary BAdd (Const ca) (Var 0))))
    (Seq (Ite (Compare Ule (Const (W 67108864)) (Var 2)) (Stop (Const (W 0))) Skip)
      (Seq (Ite (Compare Ule (Len64T ra (Var 0)) (Var 2)) (Stop (Const (W 560))) Skip)
        (Seq (Assign 3 (Var 2)) (Seq (Assign 5 (Ld64T sa (Var 0) (Const (W 0)))) tail)))).
Definition nullaryPushSlot sa :=
  Seq (Assign 7 (Binary BAdd (Ld64T sa (Var 0) (Const (W 1))) (Const (W 2))))
    (Seq (St64T sa (Var 0) (Binary BAdd (Var 7) (Binary BMul (Var 1) (Const (W 2))))
      (Binary BAdd (Binary BAdd (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)) (Var 2)) (Const (W 1))))
      (St64T sa (Var 0) (Binary BAdd (Binary BAdd (Var 7) (Binary BMul (Var 1) (Const (W 2)))) (Const (W 1))) (Var 6))).
Definition nullaryPushInsert ra sa ca tail :=
  Seq (St64T ra (Var 0) (Var 3) (Const (W 0)))
    (Seq (Assign 6 (Const (W 0)))
      (Seq (nullaryPushSlot sa)
        (Seq (St64 1 (Binary BAdd (Const ca) (Binary BAnd (Var 0) (Const (W 1))))
          (Binary BAdd (Var 2) (Const (W 1)))) tail))).
Definition nullaryGrowCondition :=
  Compare Ult (Binary BMul (Binary BAdd (Var 5) (Const (W 8))) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 2) (Const (W 1))) (Const (W 4))).
Definition nullaryPushBody ra sa ca growth := nullaryPushHead ra sa ca
  (nullaryPushInsert ra sa ca (Seq (Ite nullaryGrowCondition growth Skip) (Return [Var 2]))).
Definition exactNullaryPush ra sa ca growth := FunDecl 2 25 (nullaryPushBody ra sa ca growth).
End AguaLArenaNullaryPushCode.
