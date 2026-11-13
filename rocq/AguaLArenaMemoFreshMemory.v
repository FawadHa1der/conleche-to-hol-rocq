(** Memory operations of the actual non-growing fresh memo put, in source
    order: epoch and keys, the live-count control word, then the value. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLHeapWrites AguaLBceState AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoRecordGeometry.
Import ListNotations X64Words AguaL AguaLHeapWrites AguaLBceState AguaLArenaMemory
  AguaLArenaMemoLayout AguaLArenaMemoGeometry AguaLArenaMemoRecordGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreshMemory.
Definition memoFreshHead schema m slot epoch key1 key2 :=
  set64 (set64 (set64 m (tier0 (memoArray schema)) (memoAddress slot 0) epoch)
    (tier0 (memoArray schema)) (memoAddress slot 1) key1)
    (tier0 (memoArray schema)) (memoAddress slot 2) key2.
Definition memoFreshMemory schema m slot epoch key1 key2 value count :=
  set64 (set64 (memoFreshHead schema m slot epoch key1 key2) (tier0 1)
    (add (memoControl schema) (W 1)) count)
    (tier0 (memoArray schema)) (memoAddress slot 3) value.
Local Opaque U W.
Lemma memo_fresh_size schema m slot epoch key1 key2 value count a :
  List.length (words (memoFreshMemory schema m slot epoch key1 key2 value count) a)=List.length (words m a).
Proof. unfold memoFreshMemory,memoFreshHead;repeat rewrite size_set64;reflexivity. Qed.
Lemma memo_fresh_head_size schema m slot epoch key1 key2 a :
  List.length (words (memoFreshHead schema m slot epoch key1 key2) a)=List.length (words m a).
Proof. unfold memoFreshHead;repeat rewrite size_set64;reflexivity. Qed.
Lemma memo_write_self m a i v : bound i (words m a)=true -> readWord (set64 m a i v) a i=v.
Proof. intro Bound;rewrite read_word_set64,tierEq_self,X64Words.eqb_refl,Bound;reflexivity. Qed.
Lemma memo_fresh_head_field schema m slot epoch key1 key2 field :
  0<=field<3 -> (forall offset,0<=offset<3 -> bound (memoAddress slot offset) (words m (tier0 (memoArray schema)))=true) ->
  readWord (memoFreshHead schema m slot epoch key1 key2) (tier0 (memoArray schema)) (memoAddress slot field)=
    if Z.eqb field 0 then epoch else if Z.eqb field 1 then key1 else key2.
Proof.
  intros Field Bounds;assert (Cases:field=0 \/ field=1 \/ field=2) by lia.
  destruct Cases as [Zero|[One|Two]];subst field;cbn [Z.eqb];unfold memoFreshHead.
  - repeat rewrite read_word_set64_index by (apply memo_address_different_field;lia).
    apply memo_write_self;apply Bounds;lia.
  - rewrite read_word_set64_index by (apply memo_address_different_field;lia).
    apply memo_write_self;unfold bound;rewrite size_set64;apply Bounds;lia.
  - apply memo_write_self;unfold bound;repeat rewrite size_set64;apply Bounds;lia.
Qed.
Theorem memo_fresh_field schema m slot epoch key1 key2 value count field :
  memoArray schema<>1%nat -> 0<=field<4 ->
  (forall offset,0<=offset<4 -> bound (memoAddress slot offset) (words m (tier0 (memoArray schema)))=true) ->
  readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress slot field)=
    if Z.eqb field 0 then epoch else if Z.eqb field 1 then key1 else if Z.eqb field 2 then key2 else value.
Proof.
  intros Ctl Field Bounds;unfold memoFreshMemory.
  destruct (Z.eq_dec field 3) as [Last|Earlier].
  - subst field;cbn [Z.eqb];apply memo_write_self;unfold bound;rewrite size_set64,memo_fresh_head_size;apply Bounds;lia.
  - rewrite read_word_set64_index by (apply memo_address_different_field;lia).
    rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
    rewrite memo_fresh_head_field by (try lia;intros;apply Bounds;lia).
    destruct (Z.eqb field 0) eqn:Zero;[reflexivity|];destruct (Z.eqb field 1) eqn:One;[reflexivity|].
    assert (field=2) by (apply Z.eqb_neq in Zero,One;lia).
    subst field;reflexivity.
Qed.
Theorem memo_fresh_other schema m slot epoch key1 key2 value count j field :
  memoArray schema<>1%nat -> U slot<4611686018427387904 -> U j<4611686018427387904 ->
  slot<>j -> 0<=field<4 ->
  readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (memoAddress j field)=
  readWord m (tier0 (memoArray schema)) (memoAddress j field).
Proof.
  intros Ctl Slot J Different Field;unfold memoFreshMemory,memoFreshHead.
  rewrite read_word_set64_index by (apply memo_address_different_slot;try assumption;lia).
  rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  repeat rewrite read_word_set64_index by (apply memo_address_different_slot;try assumption;lia).
  reflexivity.
Qed.
Print Assumptions memo_fresh_field.
Print Assumptions memo_fresh_other.
End AguaLArenaMemoFreshMemory.
