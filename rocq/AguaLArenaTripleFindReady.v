(** Real let/projection header reads establish the initial fingerprint probe;
    query fields are unchanged by canonical control-register updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaTripleFindModel
  AguaLArenaTripleExprLayout AguaLArenaGrowHash AguaLArenaTripleFindCode.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaSlots AguaLArenaProbe AguaLArenaStoreProbe AguaLArenaFindHead AguaLArenaTripleFindModel
  AguaLArenaTripleExprLayout AguaLArenaGrowHash AguaLArenaTripleFindCode.
Unset Implicit Arguments.
Module AguaLArenaTripleFindReady.
Local Opaque U W tripleMatch.
Definition tripleFindProbe kind m tier pre num third hash := storeProbe (constructorSchema(tripleExprConstructor kind)) m tier
  ((tripleMatch kind) m tier pre num third) false hash hash.
Local Opaque U W fnvTriple.
Theorem triple_find_ready kind s header offset generation :
  getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA (tripleSlotArray kind) (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  (tripleProbeAt kind) (setLoc (headState s header offset generation) 7 (locals s 1))=
    (tripleFindProbe kind) (heap s) (locals s 0) (locals s 10) (locals s 11) (locals s 12) (locals s 1).
Proof.
  intros Header Offset Generation Counter; unfold tripleProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold tripleFindProbe,storeProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  cbn [tripleSlotArray];fold (tripleSlotArray kind); rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Lemma triple_find_probe_hash kind m t pre num third : (tripleFindProbe kind) m t pre num third (fnvTriple pre num third)=(tripleProbe kind) m t pre num third.
Proof. reflexivity. Qed.
Print Assumptions triple_find_ready.
End AguaLArenaTripleFindReady.
