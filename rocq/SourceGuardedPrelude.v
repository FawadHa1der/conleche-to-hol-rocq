(** The pinned prelude satisfies the real 64-bit input-size guard and
    reconstructs the same eleven records through the located parser. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax Frontend ExportC ExportLocated SourcePreludeBytes SourcePreludeParse.
Unset Implicit Arguments.
Module SourceGuardedPrelude.
Theorem bounded:length SourcePreludeBytes.bytes<ExportLocated.addressSpace.
Proof.
  assert(small:(length SourcePreludeBytes.bytes <? Nat.pow 2 14)=true)by(vm_compute;reflexivity).
  apply Nat.ltb_lt in small;unfold ExportLocated.addressSpace.
  apply(Nat.lt_le_trans _ (Nat.pow 2 14));[exact small|apply Nat.pow_le_mono_r;lia].
Qed.
Local Opaque SourcePreludeBytes.bytes SourcePreludeBytes.chunks SourcePreludeParse.state.
Theorem parsed:ExportLocated.parseBytes SourcePreludeBytes.bytes=inr SourcePreludeParse.state.
Proof.
  apply ExportLocated.bytes_accepted_iff;split;[exact bounded|].
  exact SourcePreludeParse.parsed_exact.
Qed.
End SourceGuardedPrelude.
Print Assumptions SourceGuardedPrelude.parsed.
