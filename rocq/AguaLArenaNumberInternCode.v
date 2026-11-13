(** The numeric-name protocol has a fingerprint and full-word record match.
    It unconditionally probes persistent names before the scratch tier. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaPackedInternCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaPackedInternCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberInternCode.
Definition numberInternBody findName pushName pb sb := Seq (Assign 2 (fnvPairExpr (Var 0) (Var 1)))
  (Seq (packedFindCall findName (W 0)) (Seq (packedHit pb)
    (Seq (Ite packedOpen (packedScratch findName pushName sb) Skip)
      (Seq (packedPushCall pushName (W 0)) (packedReturn pb))))).
Definition exactNumberIntern findName pushName pb sb := FunDecl 2 8 (numberInternBody findName pushName pb sb).
End AguaLArenaNumberInternCode.
