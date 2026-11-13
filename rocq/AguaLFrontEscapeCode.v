(** Actual single-escape and high-surrogate helper syntax. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeCode.
Definition escapeNext n := Binary BAdd (Var 0) (Const(W n)).
Definition escapePair high low := Binary BAdd (Binary BAdd
  (Binary BShl (Binary BAnd high (Const(W 1023))) (Const(W 10)))
  (Binary BAnd low (Const(W 1023)))) (Const(W 65536)).
Definition escapeSurBody byteName hexName :=
  Seq (Call [3%nat] byteName [escapeNext 6;Var 1])
  (Seq (Call [4%nat] byteName [escapeNext 7;Var 1])
  (Seq (Call [5%nat] byteName [escapeNext 8;Var 1])
  (Seq (Ite (CAnd (Compare Eq (Var 3) (Const(W 92))) (CAnd (Compare Eq (Var 4) (Const(W 117)))
    (COr (Compare Eq (Var 5) (Const(W 100))) (Compare Eq (Var 5) (Const(W 68))))))
    (Seq (Call [6%nat;7%nat] hexName [escapeNext 9;Var 1])
      (Ite (Compare Ne (Var 6) (Const(W 0)))
        (Seq (Ite (Compare Ult (Var 7) (Const(W 3072))) (Return[Const(W 65533);escapeNext 6]) Skip)
          (Return[escapePair (Var 2) (Var 7);escapeNext 12])) Skip)) Skip)
    (Return[Const(W 65533);escapeNext 6])))).
Definition exactEscapeSur byteName hexName := FunDecl 3 8 (escapeSurBody byteName hexName).
Definition escapeSimple character value rest :=
  Seq (Ite (Compare Eq (Var 2) (Const(W character))) (Return[Const(W 1);Const(W value);escapeNext 2]) Skip) rest.
Definition escapeOneBody byteName hexName surName :=
  Seq (Call [2%nat] byteName [escapeNext 1;Var 1])
  (Seq (Ite (COr (Compare Eq (Var 2) (Const(W 34)))
    (COr (Compare Eq (Var 2) (Const(W 92))) (Compare Eq (Var 2) (Const(W 47)))))
    (Return[Const(W 1);Var 2;escapeNext 2]) Skip)
  (escapeSimple 98 8 (escapeSimple 102 12 (escapeSimple 110 10 (escapeSimple 114 13 (escapeSimple 116 9
  (Seq (Ite (Compare Ne (Var 2) (Const(W 117))) (Return[Const(W 0);Const(W 0);Const(W 0)]) Skip)
  (Seq (Call [3%nat;4%nat] hexName [escapeNext 2;Var 1])
  (Seq (Ite (Compare Eq (Var 3) (Const(W 0))) (Return[Const(W 0);Const(W 0);Const(W 0)]) Skip)
  (Seq (Ite (COr (Compare Ult (Var 4) (Const(W 55296))) (Compare Ule (Const(W 57344)) (Var 4)))
    (Return[Const(W 1);Var 4;escapeNext 6]) Skip)
  (Seq (Ite (Compare Ule (Const(W 56320)) (Var 4)) (Return[Const(W 1);Const(W 65533);escapeNext 6]) Skip)
  (Seq (Call [5%nat;6%nat] surName [Var 0;Var 1;Var 4]) (Return[Const(W 1);Var 5;Var 6]))))))))))))).
Definition exactEscapeOne byteName hexName surName := FunDecl 2 7 (escapeOneBody byteName hexName surName).
End AguaLFrontEscapeCode.
