(** Schema observations of a relocated record, without header or control updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoMoveMemory AguaLArenaMemoMoveObserve AguaLArenaMemoFreshObservations.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoMoveMemory AguaLArenaMemoMoveObserve AguaLArenaMemoFreshObservations.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveObservations.
Local Opaque U W.
Theorem memo_move_here schema m slot epoch key1 key2 value :
  
  (forall field,0<=field<4 -> bound (memoAddress slot field) (words m (tier0 (memoArray schema)))=true) ->
  let final:=memoMoveMemory (memoArray schema) m slot epoch key1 key2 value in
  memoSlotStamp schema final slot=epoch /\ memoKey1 schema final slot=key1 /\
  memoKey2 schema final slot=key2 /\ memoValue schema final slot=value.
Proof.
  intro Bounds;cbn zeta;repeat split.
  - rewrite <-memo_stamp_address;rewrite memo_move_field by (try assumption;lia);reflexivity.
  - change (readWord (memoMoveMemory (memoArray schema) m slot epoch key1 key2 value) (tier0 (memoArray schema)) (memoAddress slot 1)=key1);rewrite memo_move_field by (try assumption;lia);reflexivity.
  - change (readWord (memoMoveMemory (memoArray schema) m slot epoch key1 key2 value) (tier0 (memoArray schema)) (memoAddress slot 2)=key2);rewrite memo_move_field by (try assumption;lia);reflexivity.
  - change (readWord (memoMoveMemory (memoArray schema) m slot epoch key1 key2 value) (tier0 (memoArray schema)) (memoAddress slot 3)=value);rewrite memo_move_field by (try assumption;lia);reflexivity.
Qed.
Theorem memo_move_elsewhere schema m slot epoch key1 key2 value j :
   U slot<4611686018427387904 -> U j<4611686018427387904 -> slot<>j ->
  let final:=memoMoveMemory (memoArray schema) m slot epoch key1 key2 value in
  memoSlotStamp schema final j=memoSlotStamp schema m j /\ memoKey1 schema final j=memoKey1 schema m j /\
  memoKey2 schema final j=memoKey2 schema m j /\ memoValue schema final j=memoValue schema m j.
Proof.
  intros Slot J Different;cbn zeta;repeat split.
  - rewrite <-!memo_stamp_address;apply memo_move_other_slot;try assumption;lia.
  - change (readWord (memoMoveMemory (memoArray schema) m slot epoch key1 key2 value) (tier0 (memoArray schema)) (memoAddress j 1)=readWord m (tier0 (memoArray schema)) (memoAddress j 1));apply memo_move_other_slot;try assumption;lia.
  - change (readWord (memoMoveMemory (memoArray schema) m slot epoch key1 key2 value) (tier0 (memoArray schema)) (memoAddress j 2)=readWord m (tier0 (memoArray schema)) (memoAddress j 2));apply memo_move_other_slot;try assumption;lia.
  - change (readWord (memoMoveMemory (memoArray schema) m slot epoch key1 key2 value) (tier0 (memoArray schema)) (memoAddress j 3)=readWord m (tier0 (memoArray schema)) (memoAddress j 3));apply memo_move_other_slot;try assumption;lia.
Qed.
Print Assumptions memo_move_here.
Print Assumptions memo_move_elsewhere.
End AguaLArenaMemoMoveObservations.
