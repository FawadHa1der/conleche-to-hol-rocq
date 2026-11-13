(** Physical observations of a relocated four-word record. Distinct bounded
    slots, headers, and other arrays retain their exact previous contents. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoGeometry
  AguaLArenaMemoRecordGeometry AguaLArenaMemoFreshMemory AguaLArenaMemoMoveMemory.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoGeometry
  AguaLArenaMemoRecordGeometry AguaLArenaMemoFreshMemory AguaLArenaMemoMoveMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoMoveObserve.
Local Opaque U W add mul.
Theorem memo_move_field array m slot epoch key1 key2 value field :
  0<=field<4 -> (forall offset,0<=offset<4 -> bound (memoAddress slot offset) (words m (tier0 array))=true) ->
  readWord (memoMoveMemory array m slot epoch key1 key2 value) (tier0 array) (memoAddress slot field)=
    if Z.eqb field 0 then epoch else if Z.eqb field 1 then key1 else if Z.eqb field 2 then key2 else value.
Proof.
  intros Field Bounds;assert (Cases:field=0 \/ field=1 \/ field=2 \/ field=3) by lia.
  destruct Cases as [Zero|[One|[Two|Three]]];subst field;cbn [Z.eqb];unfold memoMoveMemory;
    repeat rewrite read_word_set64_index by (apply memo_address_different_field;lia);
    apply memo_write_self;unfold bound;repeat rewrite size_set64;apply Bounds;lia.
Qed.
Theorem memo_move_other_slot array m slot epoch key1 key2 value j field :
  U slot<4611686018427387904 -> U j<4611686018427387904 -> slot<>j -> 0<=field<4 ->
  readWord (memoMoveMemory array m slot epoch key1 key2 value) (tier0 array) (memoAddress j field)=
  readWord m (tier0 array) (memoAddress j field).
Proof.
  intros Slot J Different Field;unfold memoMoveMemory;
    repeat rewrite read_word_set64_index by (apply memo_address_different_slot;try assumption;lia);reflexivity.
Qed.
Theorem memo_move_other_array array m slot epoch key1 key2 value a index : tier0 array<>a ->
  readWord (memoMoveMemory array m slot epoch key1 key2 value) a index=readWord m a index.
Proof. intro Different;unfold memoMoveMemory;repeat rewrite read_word_set64_other by congruence;reflexivity. Qed.
Theorem memo_move_header array m slot epoch key1 key2 value header :
  1<=U slot<4611686018427387904 -> 0<=header<3 ->
  readWord (memoMoveMemory array m slot epoch key1 key2 value) (tier0 array) (W header)=readWord m (tier0 array) (W header).
Proof.
  intros Slot Header;unfold memoMoveMemory;
    repeat rewrite read_word_set64_index by (apply memo_address_not_header;try assumption;lia);reflexivity.
Qed.
Print Assumptions memo_move_field.
Print Assumptions memo_move_other_slot.
End AguaLArenaMemoMoveObserve.
