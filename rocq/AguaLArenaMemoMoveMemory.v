(** The four actual writes relocating a memo record, without a control-word
    update; the rehash loop maintains its count in local 5. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoGeometry.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveMemory.
Definition memoMoveMemory array m slot epoch key1 key2 value :=
  set64 (set64 (set64 (set64 m (tier0 array) (memoAddress slot 0) epoch)
    (tier0 array) (memoAddress slot 1) key1)
    (tier0 array) (memoAddress slot 2) key2)
    (tier0 array) (memoAddress slot 3) value.
Theorem memo_move_size array m slot epoch key1 key2 value a :
  List.length (words (memoMoveMemory array m slot epoch key1 key2 value) a)=List.length (words m a).
Proof. unfold memoMoveMemory;repeat rewrite size_set64;reflexivity. Qed.
Print Assumptions memo_move_size.
End AguaLArenaMemoMoveMemory.
