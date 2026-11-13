(** Real numeric-name header reads establish the initial fingerprint probe;
    query fields are unchanged by canonical control-register updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaNumberFindModel
  AguaLArenaNameNumberRelation AguaLArenaGrowHash.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaNumberFindModel
  AguaLArenaNameNumberRelation AguaLArenaGrowHash.
Unset Implicit Arguments.
Module AguaLArenaNumberFindReady.
Definition numberFindProbe m tier pre num hash := storeProbe (constructorSchema CNum) m tier
  (nameNumberMatch m tier pre num) false hash hash.
Local Opaque U W fnvPair.
Theorem number_find_ready s header offset generation :
  getZ (words (heap s) (tierA 38 (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA 38 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  numberProbeAt (setLoc (headState s header offset generation) 7 (locals s 1))=
    numberFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1).
Proof.
  intros Header Offset Generation Counter; unfold numberProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold numberFindProbe,storeProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  cbn [constructorSchema slotArray]; rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Lemma number_find_probe_hash m t pre num : numberFindProbe m t pre num (fnvPair pre num)=nameNumberProbe m t pre num.
Proof. reflexivity. Qed.
Print Assumptions number_find_ready.
End AguaLArenaNumberFindReady.
