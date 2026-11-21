(** Real literal header reads establish the initial fingerprint probe;
    query fields are unchanged by canonical control-register updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaLiteralKindFindModel
   AguaLArenaLiteralMatch  .
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaLiteralKindFindModel
   AguaLArenaLiteralMatch  .
Unset Implicit Arguments.
Module AguaLArenaLiteralKindFindReady.
Definition literalKindFindProbe kind m tier o l hash := storeProbe (constructorSchema CLit) m tier
  (fun i=>literalMatchValue kind m tier i o l hash) false hash hash.
Local Opaque U W.
Theorem literal_kind_find_ready kind s header offset generation :
  getZ (words (heap s) (tierA 3 (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA 3 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  literalKindProbeAt kind (setLoc (headState s header offset generation) 7 (locals s 1))=
    literalKindFindProbe kind (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1).
Proof.
  intros Header Offset Generation Counter; unfold literalKindProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold literalKindFindProbe,storeProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  cbn [constructorSchema slotArray]; rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Print Assumptions literal_kind_find_ready.
End AguaLArenaLiteralKindFindReady.
