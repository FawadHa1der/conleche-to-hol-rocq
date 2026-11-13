(** Exact epoch/key/value observations after installing a fresh memo record,
    with all other physically representable records preserved. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoFreshMemory.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoFreshMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreshObservations.
Local Opaque U W.
Lemma memo_stamp_address schema m j :
  readWord m (tier0 (memoArray schema)) (memoAddress j 0)=memoSlotStamp schema m j.
Proof. unfold memoAddress,memoSlotStamp;rewrite add_zero;reflexivity. Qed.
Theorem memo_fresh_here schema m slot epoch key1 key2 value count :
  memoArray schema<>1%nat ->
  (forall field,0<=field<4 -> bound (memoAddress slot field) (words m (tier0 (memoArray schema)))=true) ->
  let final:=memoFreshMemory schema m slot epoch key1 key2 value count in
  memoSlotStamp schema final slot=epoch /\ memoKey1 schema final slot=key1 /\
  memoKey2 schema final slot=key2 /\ memoValue schema final slot=value.
Proof.
  intros Ctl Bounds;cbn zeta;repeat split.
  - rewrite <-memo_stamp_address;rewrite memo_fresh_field by (try assumption;lia);reflexivity.
  - change (readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress slot 1)=key1);rewrite memo_fresh_field by (try assumption;lia);reflexivity.
  - change (readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress slot 2)=key2);rewrite memo_fresh_field by (try assumption;lia);reflexivity.
  - change (readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress slot 3)=value);rewrite memo_fresh_field by (try assumption;lia);reflexivity.
Qed.
Theorem memo_fresh_elsewhere schema m slot epoch key1 key2 value count j :
  memoArray schema<>1%nat -> U slot<4611686018427387904 -> U j<4611686018427387904 -> slot<>j ->
  let final:=memoFreshMemory schema m slot epoch key1 key2 value count in
  memoSlotStamp schema final j=memoSlotStamp schema m j /\ memoKey1 schema final j=memoKey1 schema m j /\
  memoKey2 schema final j=memoKey2 schema m j /\ memoValue schema final j=memoValue schema m j.
Proof.
  intros Ctl Slot J Different;cbn zeta;repeat split.
  - rewrite <-!memo_stamp_address;apply memo_fresh_other;try assumption;lia.
  - change (readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress j 1)=readWord m (tier0 (memoArray schema)) (memoAddress j 1));apply memo_fresh_other;try assumption;lia.
  - change (readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress j 2)=readWord m (tier0 (memoArray schema)) (memoAddress j 2));apply memo_fresh_other;try assumption;lia.
  - change (readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress j 3)=readWord m (tier0 (memoArray schema)) (memoAddress j 3));apply memo_fresh_other;try assumption;lia.
Qed.
Print Assumptions memo_fresh_here.
Print Assumptions memo_fresh_elsewhere.
End AguaLArenaMemoFreshObservations.
