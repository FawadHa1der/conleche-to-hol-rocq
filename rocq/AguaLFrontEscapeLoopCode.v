(** Exact optimized string-to-pool loop: scan a plain run, bulk-copy it,
    then decode and encode one escape.  No source phase is a primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeLoopCode.
Definition escapeClasses := map (fun i=>if Nat.eqb i 92 then B 1 else B 0) (seq 0 256).
Definition escapeRunCode classes :=
  Seq (Scan8 8 (ArrBytes 243) (Var 4) (Var 1) classes)
  (Seq (Assign 11 (Binary BAdd (Var 10) (Var 3)))
  (Seq (Assign 12 (Binary BSub (Var 8) (Var 4)))
  (Seq (Ite (Compare Ult (Len64T 0 (Var 9)) (Var 11)) (Stop(Const(W 0))) Skip)
  (Seq (Ite (Compare Ult (Binary BSub (Len64T 0 (Var 9)) (Var 11)) (Var 12)) (Stop(Const(W 0))) Skip)
  (Seq (Copy8W (Tier 0 (Var 9)) (Var 11) (ArrBytes 243) (Var 4) (Var 12))
  (Seq (Assign 3 (Binary BAdd (Var 3) (Var 12))) (Assign 4 (Var 8)))))))).
Definition escapeLoopCode classes escapeName utf8Name :=
  While (Compare Ult (Var 4) (Var 1))
  (Seq (escapeRunCode classes)
    (Ite (Compare Ult (Var 4) (Var 1))
      (Seq (Call [6%nat;7%nat;8%nat] escapeName [Var 4;Var 1])
      (Seq (Ite (Compare Eq (Var 6) (Const(W 0))) (Stop(Const(W 0))) Skip)
      (Seq (Call [3%nat] utf8Name [Var 2;Var 3;Var 7])
      (Seq (Ite (Compare Ule (Var 8) (Var 4)) (Stop(Const(W 0))) Skip) (Assign 4 (Var 8)))))) Skip)).
Definition strPutEscapeBody classes escapeName utf8Name :=
  Seq (Ite (Compare Ult (Var 1) (Var 0)) (Stop(Const(W 0))) Skip)
  (Seq (Ite (Compare Ult (Len8 243) (Var 1)) (Stop(Const(W 0))) Skip)
  (Seq (Assign 2 (Ld64 1 (Const(W 0))))
  (Seq (Assign 9 (Binary BShr (Var 2) (Const(W 40))))
  (Seq (Assign 10 (Binary BAnd (Var 2) (Const(W 1099511627775))))
  (Seq (Ite (Compare Ult (Len64T 0 (Var 9)) (Var 10)) (Stop(Const(W 0))) Skip)
  (Seq (Assign 4 (Var 0))
  (Seq (escapeLoopCode classes escapeName utf8Name)
  (Seq (St64 1 (Const(W 0)) (Binary BAdd (Var 2) (Var 3))) (Return[Var 2;Var 3]))))))))).
Definition exactStrPutEscape classes escapeName utf8Name := FunDecl 2 13 (strPutEscapeBody classes escapeName utf8Name).
End AguaLFrontEscapeLoopCode.
