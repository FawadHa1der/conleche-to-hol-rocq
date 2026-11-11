(** Exact kgrowH1/H2/H3 source setup from pinned Arena/ConsLib.lean. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowHeadCode.
Definition growHead1 sa :=
  Seq (Assign 2 (Binary BAdd (Ld64T sa (Var 0) (Const (W 0))) (Const (W 8))))
  (Seq (Assign 1 (Binary BMul (Var 2) (Const (W 2))))
  (Seq (Assign 6 (Ld64T sa (Var 0) (Const (W 1))))
  (Seq (Assign 5 (Binary BAdd (Var 6) (Const (W 2))))
       (Assign 4 (Binary BSub (Len64T sa (Var 0)) (Const (W 2))))))).
Definition growHead2 sa :=
  Seq (Ite (Compare Ult (Var 4) (Binary BAdd (Var 6) (Binary BMul (Var 1) (Const (W 2)))))
    (Stop (Const (W 0))) Skip)
    (St64T sa (Var 0) (Const (W 0)) (Binary BSub (Var 1) (Const (W 8)))).
Definition growHead3 :=
  Seq (Assign 7 (Binary BAdd (Var 5) (Binary BMul (Var 2) (Const (W 2)))))
      (Assign 8 (Binary BShr (Var 2) (Const (W 2)))).
Definition growHead sa := Seq (growHead1 sa) (Seq (growHead2 sa) growHead3).
Definition growHead1State sa s header offset :=
  let n:=add header (W 8) in
  setLoc (setLoc (setLoc (setLoc (setLoc s 2 n) 1 (mul n (W 2))) 6 offset)
    5 (add offset (W 2))) 4 (sub (len64 (heap s) (tierA sa (locals s 0))) (W 2)).
Definition growHead2State sa s :=
  setHeap s (set64 (heap s) (tierA sa (locals s 0)) (W 0) (sub (locals s 1) (W 8))).
Definition growHead3State s := setLoc
  (setLoc s 7 (add (locals s 5) (mul (locals s 2) (W 2))))
  8 (evalBin BShr (locals s 2) (W 2)).
End AguaLArenaGrowHeadCode.
