(** The exact four-word relocation body of MemoLib.mmoveG. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoFreeCode.
Import X64Words X64CompilerBin AguaL AguaLArenaMemoFreeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveCode.
Definition memoMoveOldIndex := Binary BMul (Var 3) (Const (W 4)).
Definition memoMoveNewIndex := Binary BMul (Var 4) (Const (W 4)).
Definition memoMoveWrite array :=
  Seq (St64 array memoMoveNewIndex (Var 6))
  (Seq (St64 array (Binary BAdd memoMoveNewIndex (Const (W 1))) (Var 10))
  (Seq (St64 array (Binary BAdd memoMoveNewIndex (Const (W 2))) (Var 11))
  (Seq (St64 array (Binary BAdd memoMoveNewIndex (Const (W 3))) (Var 12))
    (Assign 5 (Binary BAdd (Var 5) (Const (W 1))))))).
Definition memoMoveBlock array :=
  Seq (Assign 10 (Ld64 array (Binary BAdd memoMoveOldIndex (Const (W 1)))))
  (Seq (Assign 11 (Ld64 array (Binary BAdd memoMoveOldIndex (Const (W 2)))))
  (Seq (Assign 12 (Ld64 array (Binary BAdd memoMoveOldIndex (Const (W 3)))))
  (Seq (memoFreeBlock array) (memoMoveWrite array)))).
End AguaLArenaMemoMoveCode.
