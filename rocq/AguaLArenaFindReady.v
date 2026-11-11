(** The actual header setup establishes the word model's exact initial
    array, count, generation base, query, home slot and zero counter. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindHead AguaLArenaFindModel.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindHead AguaLArenaFindModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaFindReady.
Definition nullaryProbe sa m tier hash := probe (words m (tierA sa tier)) (fun _=>true) true
  (W 0) (slotBase m tier) (slotCount sa m tier) (slotStart sa m tier)
  (home hash (slotCount sa m tier)) (W 0).
Theorem find_ready sa s header offset generation :
  getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  exactProbeAt sa (setLoc (headState s header offset generation) 7 (W 0))=
    nullaryProbe sa (heap s) (locals s 0) (locals s 1).
Proof.
  intros Header Offset Generation Counter; unfold exactProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold nullaryProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Print Assumptions find_ready.
End AguaLArenaFindReady.
