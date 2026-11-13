(** The actual memo putter template. Its growth block is an explicit source
    statement parameter; non-growing paths never assume its semantics. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemoLayout.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemoLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoPutCode.
Definition memoPutRegion schema := Ite (Compare Eq (Ld64 (memoArray schema) (Const (W 0))) (Var 6))
  (Seq (Assign 7 (Ld64 (memoArray schema) (Const (W 1)))) (Assign 8 (Ld64 (memoArray schema) (Const (W 2)))))
  (Seq (Assign 7 (Const (W 1))) (Seq (Assign 8 (Binary BShr (Len64 (memoArray schema)) (Const (W 2))))
    (Ite (Compare Ult (Const (W 16384)) (Var 8)) (Assign 8 (Const (W 16384)))
      (Assign 8 (Binary BSub (Var 8) (CmpW Ult (Const (W 0)) (Var 8))))))).
Definition memoPutFresh schema grow :=
  Seq (Assign 5 (Ld64 1 (Const (add (memoControl schema) (W 1)))))
  (Seq (Assign 6 (Binary BAdd (Ld64 1 (Const (memoControl schema))) (Const (W 1))))
  (Seq (memoPutRegion schema)
  (Seq (Ite (Compare Ult (Binary BMul (Var 8) (Const (W 3)))
    (Binary BMul (Binary BAdd (Var 5) (Const (W 1))) (Const (W 4)))) grow Skip)
  (Seq (Assign 3 (Binary BMul (Var 4) (Const (W 4))))
  (Seq (St64 (memoArray schema) (Var 3) (Var 6))
  (Seq (St64 (memoArray schema) (Binary BAdd (Var 3) (Const (W 1))) (Var 0))
  (Seq (St64 (memoArray schema) (Binary BAdd (Var 3) (Const (W 2))) (Var 1))
    (St64 1 (Const (add (memoControl schema) (W 1))) (Binary BAdd (Var 5) (Const (W 1))))))))))).
Definition memoPutBody schema grow := Seq
  (Ite (Compare Eq (Var 3) (Const (W 0))) (memoPutFresh schema grow) Skip)
  (Seq (St64 (memoArray schema) (Binary BAdd (Binary BMul (Var 4) (Const (W 4))) (Const (W 3))) (Var 2))
    (Return [Const (W 0)])).
Definition exactMemoPut schema grow := FunDecl 5 13 (memoPutBody schema grow).
End AguaLArenaMemoPutCode.
