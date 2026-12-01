(** Exact local state after the recursive parent name and checked ROM word
    reader return. The caller's tag remains available for literal dispatch. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLRomNameEntry.
Import ListNotations X64Words AguaL AguaLBceState AguaLRomNameEntry.
Unset Implicit Arguments.
Module AguaLRomNamePrepared.
Definition romNamePrepared after childValues payload:=setLocs(setLocs after[2%nat;3%nat]childValues)[4%nat][payload].
Theorem rom_name_prepared_heap after childValues payload:heap(romNamePrepared after childValues payload)=heap after.
Proof. unfold romNamePrepared;rewrite !setLocs_heap;reflexivity. Qed.
Theorem rom_name_prepared_parent after childValues payload:
 locals(romNamePrepared after childValues payload)2=hd(W 0)childValues.
Proof. reflexivity. Qed.
Theorem rom_name_prepared_cursor after childValues payload:
 locals(romNamePrepared after childValues payload)3=hd(W 0)(tl childValues).
Proof. reflexivity. Qed.
Theorem rom_name_prepared_payload after childValues payload:
 locals(romNamePrepared after childValues payload)4=payload.
Proof. reflexivity. Qed.
Theorem rom_name_prepared_tag after childValues payload s start tag:
 locals after=locals(romNameEntered s start tag)->locals(romNamePrepared after childValues payload)1=tag.
Proof.
 intro Locals;cbn[romNamePrepared setLocs setLoc locals Nat.eqb hd tl];rewrite Locals;reflexivity.
Qed.
End AguaLRomNamePrepared.
Print Assumptions AguaLRomNamePrepared.rom_name_prepared_tag.
