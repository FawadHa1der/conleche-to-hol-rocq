(** The exact unrenamed MemoLib.find function, including real header/default
    region selection and the complete two-word-key stamped probing loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoLayout.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFindCode.
Definition memoFindIndex := Binary BMul (Binary BAdd (Var 6) (Var 4)) (Const (W 4)).
Definition memoFindReturn found := Return [Const (W found);Binary BAdd (Var 6) (Var 4);Var 5].
Definition memoFindAdvance := Seq
  (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Const (W 1)))
    (CmpW Ult (Binary BAdd (Var 4) (Const (W 1))) (Var 2))))
  (Assign 5 (Binary BAdd (Var 5) (Const (W 1)))).
Definition memoFindKeys array := CAnd
  (Compare Eq (Ld64 array (Binary BAdd memoFindIndex (Const (W 1)))) (Var 0))
  (Compare Eq (Ld64 array (Binary BAdd memoFindIndex (Const (W 2)))) (Var 1)).
Definition memoFindStep array := Seq
  (Ite (Compare Ne (Ld64 array memoFindIndex) (Var 3)) (memoFindReturn 0) Skip)
  (Seq (Ite (memoFindKeys array) (memoFindReturn 1) Skip) memoFindAdvance).
Definition memoFindLoop array := While (Compare Ult (Var 5) (Var 2)) (memoFindStep array).
Definition memoFindRegion array := Ite (Compare Eq (Ld64 array (Const (W 0))) (Var 3))
  (Seq (Assign 6 (Ld64 array (Const (W 1)))) (Assign 2 (Ld64 array (Const (W 2)))))
  (Seq (Assign 6 (Const (W 1))) (Seq (Assign 2 (Binary BShr (Len64 array) (Const (W 2))))
    (Ite (Compare Ult (Const (W 16384)) (Var 2)) (Assign 2 (Const (W 16384)))
      (Assign 2 (Binary BSub (Var 2) (CmpW Ult (Const (W 0)) (Var 2))))))).
Definition memoFindHash := Seq (Assign 4 (Binary BMul (Var 1) (Const golden)))
  (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Var 0)) (Const golden)))
    (Assign 4 (Binary BMulHi (Var 4) (Var 2)))).
Definition memoFindBody schema := Seq
  (Assign 3 (Binary BAdd (Ld64 1 (Const (memoControl schema))) (Const (W 1))))
  (Seq (memoFindRegion (memoArray schema))
  (Seq (Assign 4 (Binary BMul (Var 1) (Const golden)))
  (Seq (Assign 4 (Binary BMul (Binary BAdd (Var 4) (Var 0)) (Const golden)))
  (Seq (Assign 4 (Binary BMulHi (Var 4) (Var 2)))
  (Seq (memoFindLoop (memoArray schema)) (Stop (Const (W 0)))))))).
Definition exactMemoFind schema := FunDecl 2 7 (memoFindBody schema).
End AguaLArenaMemoFindCode.
