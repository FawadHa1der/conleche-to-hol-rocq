(** Real string-name header reads establish the initial fingerprint probe;
    query fields are unchanged by canonical control-register updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaStringFindModel
  AguaLArenaNameStringRelation AguaLArenaNameStringMatch AguaLArenaNameStringHash AguaLArenaNamePoolBytes.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaStringFindModel
  AguaLArenaNameStringRelation AguaLArenaNameStringMatch AguaLArenaNameStringHash AguaLArenaNamePoolBytes.
Unset Implicit Arguments.
Module AguaLArenaStringFindReady.
Definition stringFindProbe m tier pre o l hash := storeProbe (constructorSchema CStr) m tier
  (fun i=>nameStringMatchValue m tier i pre o l hash) false hash hash.
Local Opaque U W nameStringHash.
Theorem string_find_ready s header offset generation :
  getZ (words (heap s) (tierA 36 (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA 36 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  stringProbeAt (setLoc (headState s header offset generation) 7 (locals s 1))=
    stringFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1).
Proof.
  intros Header Offset Generation Counter; unfold stringProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold stringFindProbe,storeProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  cbn [constructorSchema slotArray]; rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Lemma string_find_probe_hash m t pre o l :
  stringFindProbe m t pre o l (nameStringHash pre (namePoolBytes m o l))=nameStringProbe m t pre o l.
Proof. reflexivity. Qed.
Print Assumptions string_find_ready.
End AguaLArenaStringFindReady.
