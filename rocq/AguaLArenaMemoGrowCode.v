(** Exact MemoLib.mgrowBlkG syntax: region setup, checked rehash, header
    installation and the incoming key's free-slot search. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout
  AguaLArenaMemoFreeCode AguaLArenaMemoRehashCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout
  AguaLArenaMemoFreeCode AguaLArenaMemoRehashCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowCode.
Definition memoGrowHeader schema :=
  Seq (St64 (memoArray schema) (Const (W 0)) (Var 6))
  (Seq (St64 (memoArray schema) (Const (W 1)) (Var 7))
  (Seq (St64 (memoArray schema) (Const (W 2)) (Var 8))
    (St64 1 (Const (add (memoControl schema) (W 1))) (Var 5)))).
Definition memoGrowIncoming array := Seq (Assign 10 (Var 0)) (Seq (Assign 11 (Var 1)) (memoFreeBlock array)).
Definition memoGrowTail schema :=
  Seq (St64 (memoArray schema) (Const (W 0)) (Var 6))
  (Seq (St64 (memoArray schema) (Const (W 1)) (Var 7))
  (Seq (St64 (memoArray schema) (Const (W 2)) (Var 8))
  (Seq (St64 1 (Const (add (memoControl schema) (W 1))) (Var 5))
    (memoGrowIncoming (memoArray schema))))).
Definition memoGrowBlock schema :=
  Seq (Assign 3 (Var 7))
  (Seq (Assign 7 (Binary BAdd (Var 7) (Var 8)))
  (Seq (Assign 8 (Binary BMul (Var 8) (Const (W 2))))
  (Seq (Ite (Compare Eq (Var 8) (Const (W 0))) (Stop (Const (W 0))) Skip)
  (Seq (Ite (Compare Ult (Binary BShr (Len64 (memoArray schema)) (Const (W 2)))
    (Binary BAdd (Var 7) (Var 8))) (Stop (Const (W 0))) Skip)
  (Seq (Assign 5 (Const (W 0)))
  (Seq (memoRehashLoop (memoArray schema)) (memoGrowTail schema))))))).
End AguaLArenaMemoGrowCode.
