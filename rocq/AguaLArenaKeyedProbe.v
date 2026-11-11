(** Canonical exact probe initialization for arbitrary one/two-word key values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindHead AguaLArenaFindModel.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots AguaLArenaProbe
  AguaLArenaFindHead AguaLArenaFindModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaKeyedProbe.
Definition keyedProbe sa m tier hash key := probe (words m (tierA sa tier)) (fun _=>true) true
  key (slotBase m tier) (slotCount sa m tier) (slotStart sa m tier)
  (home hash (slotCount sa m tier)) (W 0).
Theorem keyed_find_ready sa s header offset generation key :
  getZ (words (heap s) (tierA sa (locals s 0))) (U (W 0))=Some header ->
  getZ (words (heap s) (tierA sa (locals s 0))) (U (W 1))=Some offset ->
  getZ (words (heap s) (tier0 1)) (U (W 62))=Some generation -> locals s 4=W 0 ->
  exactProbeAt sa (setLoc (headState s header offset generation) 7 key)=
    keyedProbe sa (heap s) (locals s 0) (locals s 1) key.
Proof.
  intros Header Offset Generation Counter; unfold exactProbeAt,headState; cbn [setLoc heap locals Nat.eqb].
  unfold keyedProbe,slotBase,slotCount,slotStart,slotOffset,readWord,getD.
  rewrite Header,Offset,Generation,Counter; reflexivity.
Qed.
Print Assumptions keyed_find_ready.
End AguaLArenaKeyedProbe.
