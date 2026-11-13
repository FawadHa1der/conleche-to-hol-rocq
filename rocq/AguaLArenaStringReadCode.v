(** Exact source syntax of the shared pool hash/equality readers and the
    string-name record match; calls remain ordinary L calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaPoolResolve AguaLArenaGrowHash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaPoolResolve AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringReadCode.
Definition limbsCompare := Compare Ne
  (Ld64T 0 (Var 4) (Binary BAdd (Var 5) (Var 3)))
  (Ld64T 0 (Var 6) (Binary BAdd (Var 7) (Var 3))).
Definition limbsEqBody := Seq (Ite limbsCompare (Return [Const (W 0)]) Skip)
  (Assign 3 (Binary BAdd (Var 3) (Const (W 1)))).
Definition limbsEqLoop := While (Compare Ult (Var 3) (Var 2)) limbsEqBody.
Definition exactLimbsEq := FunDecl 3 8
  (Seq (sliceResolve 0 2 4 5) (Seq (sliceResolve 1 2 6 7)
    (Seq limbsEqLoop (Return [Const (W 1)])))).
Definition litHashBody := Seq (Assign 3 (Binary BMul
  (Binary BXor (Var 3) (Ld64T 0 (Var 4) (Binary BAdd (Var 5) (Var 2)))) (Const fnvPrime)))
  (Assign 2 (Binary BAdd (Var 2) (Const (W 1)))).
Definition litHashLoop := While (Compare Ult (Var 2) (Var 1)) litHashBody.
Definition exactLitHash := FunDecl 2 6
  (Seq (Assign 3 (Const fnvSeed)) (Seq (sliceResolve 0 1 4 5)
    (Seq litHashLoop (Return [Var 3])))).
Definition exactNameStringMatch eqName := FunDecl 6 8
  (Seq (Assign 6 (Binary BMul (Var 1) (Const (W 4))))
    (Seq (Ite (Compare Ne (Ld64T 35 (Var 0) (Var 6)) (Var 2)) (Return [Const (W 0)]) Skip)
      (Seq (Ite (Compare Ne (Ld64T 35 (Var 0) (Binary BAdd (Var 6) (Const (W 3)))) (Var 5)) (Return [Const (W 0)]) Skip)
        (Seq (Ite (Compare Ne (Ld64T 35 (Var 0) (Binary BAdd (Var 6) (Const (W 2)))) (Var 4)) (Return [Const (W 0)]) Skip)
          (Seq (Call [7%nat] eqName [Ld64T 35 (Var 0) (Binary BAdd (Var 6) (Const (W 1)));Var 3;Var 4]) (Return [Var 7])))))).
End AguaLArenaStringReadCode.
