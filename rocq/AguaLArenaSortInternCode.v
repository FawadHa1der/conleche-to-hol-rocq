(** Original one-word interning with conditional persistent lookup for
    scratch handles; all find and push calls remain concrete source calls. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaWordInternCode.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaWordInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortInternCode.
Definition sortSkipExpr := Binary BAnd (Binary BShr (Var 0) (Const (W 31))) (Const (W 1)).
Definition sortSkip key := evalBin BAnd (evalBin BShr key (W 31)) (W 1).
Definition sortInternTail findName pushName pb sb :=
  Seq (Ite (Compare Eq (Var 2) (Const (W 0))) (Seq (wordFindCall findName (W 0)) (wordHit pb)) Skip)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip)
      (Seq (wordPushCall pushName (W 0)) (wordReturn pb))).
Definition sortInternBody findName pushName pb sb := Seq (Assign 1 (fnvWordExpr (Var 0)))
  (Seq (Assign 2 (Const (W 0)))
    (Seq (Ite wordOpen (Assign 2 sortSkipExpr) Skip) (sortInternTail findName pushName pb sb))).
Definition exactSortIntern findName pushName pb sb := FunDecl 1 7 (sortInternBody findName pushName pb sb).
End AguaLArenaSortInternCode.
