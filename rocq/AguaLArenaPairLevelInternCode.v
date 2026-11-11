(** Actual max/imax interning: checked packed keys and persistent-first
    lookup, with no scratch-child skip in these original functions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowHash AguaLArenaPackedInternCode.
Import X64Words AguaL AguaLArenaGrowHash AguaLArenaPackedInternCode.
Unset Implicit Arguments.
Module AguaLArenaPairLevelInternCode.
Definition pairLevelInternTail findName pushName pb sb := Seq (packedFindCall findName (W 0))
  (Seq (packedHit pb) (Seq (Ite packedOpen (packedScratch findName pushName sb) Skip)
    (Seq (packedPushCall pushName (W 0)) (packedReturn pb)))).
Definition pairLevelInternBody findName pushName pb sb := Seq (Assign 2 (fnvPairExpr (Var 0) (Var 1)))
  (Seq packedGuard (pairLevelInternTail findName pushName pb sb)).
Definition exactPairLevelIntern findName pushName pb sb := FunDecl 2 8 (pairLevelInternBody findName pushName pb sb).
End AguaLArenaPairLevelInternCode.
