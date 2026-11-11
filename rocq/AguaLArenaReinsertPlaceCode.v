(** Exact kplaceB source: keep the unmarked entry at its source, move it to
    a free slot, or swap it with the next marked entry to reinsert. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowPlaceCode.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowPlaceCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertPlaceCode.
Definition reinsertPlace sa := Ite (Compare Eq (Var 12) (Var 3))
  (Seq (St64T sa (Var 0) (growSlotAddress 3) (Var 9)) (Assign 9 (Const (W 0))))
  (Seq (Assign 6 (Ld64T sa (Var 0) (growSlotAddress 12)))
  (Seq (Assign 7 (Ld64T sa (Var 0) (Binary BAdd (growSlotAddress 12) (Const (W 1)))))
  (Seq (St64T sa (Var 0) (growSlotAddress 12) (Var 9))
  (Seq (St64T sa (Var 0) (Binary BAdd (growSlotAddress 12) (Const (W 1))) (Var 10))
    (Ite (Compare Ule (Const (W 9223372036854775808)) (Var 6))
      (Seq (St64T sa (Var 0) (growSlotAddress 3) (Var 6))
        (Seq (St64T sa (Var 0) (Binary BAdd (growSlotAddress 3) (Const (W 1))) (Var 7)) (Assign 9 (Var 6))))
      (Seq (St64T sa (Var 0) (growSlotAddress 3) (Const (W 0))) (Assign 9 (Const (W 0))))))))).
End AguaLArenaReinsertPlaceCode.
