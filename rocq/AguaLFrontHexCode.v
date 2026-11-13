(** Exact three- and four-digit helpers from Scan/Str.lean. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontHexCode.
Definition frontHexRead byteName hexName slot offset rest :=
  Seq (Call [2%nat] byteName [(if Z.eqb offset 0 then Var 0 else Binary BAdd (Var 0) (Const(W offset)));Var 1])
  (Seq (Call [3%nat;slot] hexName [Var 2])
  (Seq (Ite (Compare Eq (Var 3) (Const(W 0))) (Return[Const(W 0);Const(W 0)]) Skip) rest)).
Definition frontHex3Body byteName hexName :=
  frontHexRead byteName hexName 4 0 (frontHexRead byteName hexName 5 1 (frontHexRead byteName hexName 6 2
    (Return[Const(W 1);Binary BOr (Binary BOr (Binary BShl (Var 4) (Const(W 8))) (Binary BShl (Var 5) (Const(W 4)))) (Var 6)]))).
Definition frontHex4Body byteName hexName :=
  frontHexRead byteName hexName 4 0 (frontHexRead byteName hexName 5 1 (frontHexRead byteName hexName 6 2
  (frontHexRead byteName hexName 7 3 (Return[Const(W 1);Binary BOr (Binary BOr (Binary BOr
    (Binary BShl (Var 4) (Const(W 12))) (Binary BShl (Var 5) (Const(W 8)))) (Binary BShl (Var 6) (Const(W 4)))) (Var 7)])))).
Definition exactFrontHex3 byteName hexName := FunDecl 2 7 (frontHex3Body byteName hexName).
Definition exactFrontHex4 byteName hexName := FunDecl 2 8 (frontHex4Body byteName hexName).
End AguaLFrontHexCode.
