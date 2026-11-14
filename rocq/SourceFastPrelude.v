(** The exact pinned prelude enters through the actual modular Fast driver.
    Computation checks the source byte-list parse; the proved driver theorem
    transfers that check without evaluating the 64-bit address-space numeral. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Frontend ExportLocated SourcePreludeBytes SourcePreludeParse
 SourceGuardedPrelude ExportByteLines ExportFastDriver ExportFastFeed.
Unset Implicit Arguments.
Module SourceFastPrelude.
Theorem octets:Forall(fun c=>c<256)SourcePreludeBytes.bytes.
Proof.
 assert(valid:forallb(fun c=>c<?256)SourcePreludeBytes.bytes=true)by(vm_compute;reflexivity).
 apply Forall_forall;intros c member;apply Nat.ltb_lt.
 exact((proj1(@forallb_forall nat(fun c=>c<?256)SourcePreludeBytes.bytes))valid c member).
Qed.
Theorem byte_parse:ExportByteLines.parseLines StateD_init SourcePreludeBytes.bytes 0=inr SourcePreludeParse.state.
Proof. vm_compute;reflexivity. Qed.
Local Opaque SourcePreludeBytes.bytes SourcePreludeParse.state ExportLocated.addressSpace.
Theorem parsed:ExportFastDriver.parseBytes SourcePreludeBytes.bytes=inr SourcePreludeParse.state.
Proof.
 apply ExportFastFeed.bytes_accepted;[exact octets|].
 split;[exact SourceGuardedPrelude.bounded|exact byte_parse].
Qed.
End SourceFastPrelude.
Print Assumptions SourceFastPrelude.parsed.
