(** Real universe-list header reads establish the initial fingerprint probe;
    query fields are unchanged by canonical control-register updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaUniverseListFindModel
  AguaLArenaUniverseListRelation AguaLArenaUniverseListMatch AguaLArenaUniverseListRecord AguaLArenaPoolReadback.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaUniverseListFindModel
  AguaLArenaUniverseListRelation AguaLArenaUniverseListMatch AguaLArenaUniverseListRecord AguaLArenaPoolReadback.
Unset Implicit Arguments.
Module AguaLArenaUniverseListFindReady.
Definition universeListFindProbe m tier o l hash := storeProbe (constructorSchema CLevels) m tier
  (fun i=>universeListMatchValue m tier i o l hash) false hash hash.
Local Opaque U W universeListHash.
Theorem universe_list_find_ready s header offset generation :
  getZ (words (heap s) (tierA 40 (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA 40 (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  universeListProbeAt (setLoc (headState s header offset generation) 7 (locals s 1))=
    universeListFindProbe (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 1).
Proof.
  intros Header Offset Generation Counter; unfold universeListProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold universeListFindProbe,storeProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  cbn [constructorSchema slotArray]; rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Lemma universe_list_find_probe_hash m t o l :
  universeListFindProbe m t o l (universeListHash (poolWords m o l))=universeListProbe m t o l.
Proof. reflexivity. Qed.
Print Assumptions universe_list_find_ready.
End AguaLArenaUniverseListFindReady.
