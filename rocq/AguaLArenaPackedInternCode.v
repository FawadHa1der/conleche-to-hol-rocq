(** Original packed-pair interning protocol, including key bounds and the
    scratch-child test that skips the persistent lookup. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHash.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedInternCode.
Definition packedFindCall name tier := Call [4%nat;5%nat;6%nat;7%nat] name [Const tier;Var 0;Var 1;Var 2].
Definition packedPushCall name tier := Call [5%nat] name [Const tier;Var 0;Var 1;Var 6].
Definition packedReturn base := Return [Binary BAdd (Const base) (Var 5)].
Definition packedHit base := Ite (Compare Ne (Var 4) (Const (W 0))) (packedReturn base) Skip.
Definition packedOpen := Compare Ne (Ld64 1 (Const (W 1))) (Const (W 0)).
Definition packedScratch findName pushName sb := Seq (packedFindCall findName (W 1))
  (Seq (packedHit sb) (Seq (packedPushCall pushName (W 1)) (packedReturn sb))).
Definition packedGuard := Ite (Compare Ne (Binary BShr (Binary BOr (Var 0) (Var 1)) (Const (W 32))) (Const (W 0)))
  (Stop (Const (W 568))) Skip.
Definition packedSkipExpr := Binary BAnd (Binary BShr (Binary BOr (Var 0) (Var 1)) (Const (W 31))) (Const (W 1)).
Definition packedSkip a b := evalBin BAnd (evalBin BShr (evalBin BOr a b) (W 31)) (W 1).
Definition packedInternTail findName pushName pb sb :=
  Seq (Ite (Compare Eq (Var 3) (Const (W 0))) (Seq (packedFindCall findName (W 0)) (packedHit pb)) Skip)
    (Seq (Ite packedOpen (packedScratch findName pushName sb) Skip)
      (Seq (packedPushCall pushName (W 0)) (packedReturn pb))).
Definition packedInternBody findName pushName pb sb := Seq (Assign 2 (fnvPairExpr (Var 0) (Var 1)))
  (Seq packedGuard (Seq (Assign 3 (Const (W 0)))
    (Seq (Ite packedOpen (Assign 3 packedSkipExpr) Skip) (packedInternTail findName pushName pb sb)))).
Definition exactPackedIntern findName pushName pb sb := FunDecl 2 8 (packedInternBody findName pushName pb sb).
End AguaLArenaPackedInternCode.
