(** Actual canonical cons-find fragments from ConsLib.lean before variable
    renaming.  exactNullaryFind is precisely zero_find/nanon_find's template;
    the same load/key/advance fragments are renamed by the other instances. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaSlots.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindCode.
Definition findHead sa := Seq
  (Assign 2 (Binary BAdd (Ld64T sa (Var 0) (Const (W 0))) (Const (W 8))))
  (Seq (Assign 9 (Ld64T sa (Var 0) (Const (W 1))))
  (Seq (Assign 8 (Binary BAdd (Var 9) (Const (W 2))))
  (Seq (Assign 6 (Binary BMul (Ld64 1 (Const (W 62))) (Var 0)))
    (Assign 3 (Binary BMulHi
      (Binary BXor (Binary BMul (Var 1) (Const golden))
        (Binary BShr (Binary BMul (Var 1) (Const golden)) (Const (W 32)))) (Var 2)))))).
Definition findLoad sa := Seq
  (Assign 9 (Binary BAdd (Var 8) (Binary BMul (Var 3) (Const (W 2)))))
  (Seq (Assign 5 (Ld64T sa (Var 0) (Var 9)))
  (Seq (Ite (Compare Ule (Var 5) (Var 6))
    (Return [Const (W 0);Const (W 0);Var 3;Var 4]) Skip)
    (Assign 5 (Binary BSub (Var 5) (Var 6))))).
Definition findKey sa := Compare Eq (Ld64T sa (Var 0) (Binary BAdd (Var 9) (Const (W 1)))) (Var 7).
Definition findHit := Return [Const (W 1);Binary BSub (Var 5) (Const (W 1));Var 3;Var 4].
Definition findAdvance := Seq (Assign 3 (Binary BMul (Binary BAdd (Var 3) (Const (W 1)))
  (CmpW Ult (Binary BAdd (Var 3) (Const (W 1))) (Var 2))))
  (Assign 4 (Binary BAdd (Var 4) (Const (W 1)))).
Definition exactFindStep sa := Seq (findLoad sa) (Seq (Ite (findKey sa) findHit Skip) findAdvance).
Definition exactFindLoop sa := While (Compare Ult (Var 4) (Var 2)) (exactFindStep sa).
Definition exactFindBody sa := Seq (findHead sa)
  (Seq (Assign 7 (Const (W 0))) (Seq (exactFindLoop sa) (Stop (Const (W 0))))).
Definition exactNullaryFind sa := FunDecl 2 10 (exactFindBody sa).
End AguaLArenaFindCode.
