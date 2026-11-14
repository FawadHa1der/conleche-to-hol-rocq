(** Actual UInt32 masks, shifts, OR and addition used for a surrogate pair. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import ScanFastHexWord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module ScanFastSurrogateWord.
Definition band a b := ScanFastHexWord.wrap (Z.land a b).
Definition code v w := ScanFastHexWord.wrap
  (ScanFastHexWord.bor (ScanFastHexWord.shl (band v 1023) 10) (band w 1023) + 65536).

Lemma mask10 v : band v 1023 = v mod 1024.
Proof.
  unfold band,ScanFastHexWord.wrap.
  change ((Z.land v (Z.ones 10)) mod ScanFastHexWord.width = v mod (2^10)).
  rewrite Z.land_ones by lia. apply Z.mod_small.
  pose proof (Z.mod_pos_bound v (2^10) ltac:(lia)); unfold ScanFastHexWord.width; lia.
Qed.

Theorem code_exact v w : code v w = (v mod 1024)*1024+(w mod 1024)+65536.
Proof.
  unfold code; rewrite !mask10.
  pose proof (Z.mod_pos_bound v 1024 ltac:(lia)) as V.
  pose proof (Z.mod_pos_bound w 1024 ltac:(lia)) as W.
  rewrite ScanFastHexWord.shl_small by (unfold ScanFastHexWord.width; lia).
  rewrite ScanFastHexWord.bor_radix by (unfold ScanFastHexWord.width; lia).
  unfold ScanFastHexWord.wrap; rewrite Z.mod_small by (unfold ScanFastHexWord.width; lia).
  reflexivity.
Qed.

Theorem code_bounds v w : 65536 <= code v w < 1114112.
Proof.
  rewrite code_exact. pose proof (Z.mod_pos_bound v 1024 ltac:(lia)).
  pose proof (Z.mod_pos_bound w 1024 ltac:(lia)); lia.
Qed.
End ScanFastSurrogateWord.
Print Assumptions ScanFastSurrogateWord.code_exact.
