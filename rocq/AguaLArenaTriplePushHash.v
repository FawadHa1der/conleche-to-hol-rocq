(** The actual hash block computes all three FNV rounds. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaTripleExprLayout AguaLArenaTriplePushCode.
Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaTripleExprLayout AguaLArenaTriplePushCode.
Unset Implicit Arguments.
Module AguaLArenaTriplePushHash.
Definition triplePushHashState s:=setLoc(setLoc(setLoc(setLoc(setLoc s 21(locals s 1))22(locals s 2))23(locals s 3))
 24(fnvTriple(locals s 1)(locals s 2)(locals s 3)))9(fnvTriple(locals s 1)(locals s 2)(locals s 3)).
Local Opaque U W.
Theorem triple_push_hash p k s:step p k triplePushHash s=Ok(Normal,triplePushHashState s).
Proof. reflexivity. Qed.
End AguaLArenaTriplePushHash.
Print Assumptions AguaLArenaTriplePushHash.triple_push_hash.
