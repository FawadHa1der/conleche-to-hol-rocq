(** Exact inline level hasParam reader used by sort_push and succ_push.
    The tag table remains a literal byte array, as in the staged source. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnCode.
Definition handleTagSelector u := evalBin BAnd (evalBin BShr u (W 26)) (W 31).
Definition handleTierWord u := evalBin BAnd (evalBin BShr u (W 31)) (W 1).
Definition handleIndexWord u := evalBin BAnd u (W 1140850687).
Definition handleGeneralIndex u := evalBin BAnd
  (add (mul (evalBin BAnd (evalBin BShr u (W 30)) (W 1)) (W 1006632960)) (W 67108863)) u.
Definition handleTagWord table u := W (UB (getD (B 0) table (U (handleTagSelector u)))).
Definition handleTagExpr u := Binary BAnd (Binary BShr u (Const (W 26))) (Const (W 31)).
Definition handleTierExpr u := Binary BAnd (Binary BShr u (Const (W 31))) (Const (W 1)).
Definition handleIndexExpr u := Binary BAnd u (Const (W 1140850687)).
Definition handleGeneralExpr u := Binary BAnd
  (Binary BAdd (Binary BMul (Binary BAnd (Binary BShr u (Const (W 30))) (Const (W 1)))
    (Const (W 1006632960))) (Const (W 67108863))) u.
Definition levelColumnCheck ca := Compare Ult (Var 8) (Ld64 1 (Binary BAdd (Const ca) (Var 7))).
Definition levelColumnBranch ca col := Ite (levelColumnCheck ca) (Assign 5 (Ld64T col (Var 7) (Var 8))) Skip.
Definition levelColumnParam := Seq (Assign 8 (handleGeneralExpr (Var 1)))
  (Ite (levelColumnCheck (W 14)) (Assign 5 (Const (W 1))) Skip).
Definition levelColumnTags := Ite (Compare Eq (Var 6) (Const (W 4))) levelColumnParam
  (Ite (Compare Eq (Var 6) (Const (W 1))) (levelColumnBranch (W 6) 55)
    (Ite (Compare Eq (Var 6) (Const (W 2))) (levelColumnBranch (W 10) 56)
      (Ite (Compare Eq (Var 6) (Const (W 3))) (levelColumnBranch (W 12) 57) Skip))).
Definition levelColumnOpen := COr (Compare Eq (Var 7) (Const (W 0)))
  (Compare Ne (Ld64 1 (Const (W 1))) (Const (W 0))).
Definition levelColumnTail := Ite levelColumnOpen levelColumnTags Skip.
Definition levelColumnHead table tail := Seq (Assign 5 (Const (W 0)))
  (Seq (Assign 6 (Ldc table (handleTagExpr (Var 1))))
    (Seq (Assign 7 (handleTierExpr (Var 1))) (Seq (Assign 8 (handleIndexExpr (Var 1))) tail))).
Definition levelColumnRead table := levelColumnHead table levelColumnTail.
Definition levelColumnAt m tier idx ca col :=
  if U idx <? U (readWord m (tier0 1) (add ca tier)) then readWord m (tierA col tier) idx else W 0.
Definition levelHasParam table m u :=
  let t:=handleTierWord u in let g:=handleTagWord table u in let i:=handleIndexWord u in
  if eqb t (W 0) || negb (eqb (readWord m (tier0 1) (W 1)) (W 0)) then
    if eqb g (W 4) then
      if U (handleGeneralIndex u) <? U (readWord m (tier0 1) (add (W 14) t)) then W 1 else W 0
    else if eqb g (W 1) then levelColumnAt m t i (W 6) 55
    else if eqb g (W 2) then levelColumnAt m t i (W 10) 56
    else if eqb g (W 3) then levelColumnAt m t i (W 12) 57 else W 0
  else W 0.
End AguaLArenaLevelColumnCode.
