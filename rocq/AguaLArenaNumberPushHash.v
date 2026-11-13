(** The actual append hash block computes the FNV pair fingerprint and
    preserves memory plus the untouched inputs/control locals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaNumberPushCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaGrowHash AguaLArenaNumberPushCode.
Unset Implicit Arguments.
Module AguaLArenaNumberPushHash.
Definition numberPushHashState s := setLoc
  (setLoc (setLoc (setLoc s 20 (locals s 1)) 21 (locals s 2)) 22 (fnvPair (locals s 1) (locals s 2)))
  8 (fnvPair (locals s 1) (locals s 2)).
Local Opaque U W.
Theorem number_push_hash p k s : step p k numberPushHash s=Ok (Normal,numberPushHashState s).
Proof. reflexivity. Qed.
Print Assumptions number_push_hash.
End AguaLArenaNumberPushHash.
