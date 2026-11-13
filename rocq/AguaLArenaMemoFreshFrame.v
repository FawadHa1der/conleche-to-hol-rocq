(** Fresh slot installation preserves the epoch and region header while
    writing only the separate live-count control word. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoRecordGeometry AguaLArenaMemoFreshMemory.
Import ListNotations X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoRecordGeometry AguaLArenaMemoFreshMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoFreshFrame.
Local Opaque U W.
Theorem memo_fresh_control schema m slot epoch key1 key2 value count index :
  memoArray schema<>1%nat -> add (memoControl schema) (W 1)<>index ->
  readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 1) index=readWord m (tier0 1) index.
Proof.
  intros Ctl Different;unfold memoFreshMemory,memoFreshHead.
  rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  rewrite read_word_set64_index by exact Different.
  repeat rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  reflexivity.
Qed.
Theorem memo_fresh_count schema m slot epoch key1 key2 value count :
  memoArray schema<>1%nat -> bound (add (memoControl schema) (W 1)) (words m (tier0 1))=true ->
  readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 1) (add (memoControl schema) (W 1))=count.
Proof.
  intros Ctl Bound;unfold memoFreshMemory.
  rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  apply memo_write_self;unfold bound in *;rewrite memo_fresh_head_size;exact Bound.
Qed.
Theorem memo_fresh_header schema m slot epoch key1 key2 value count header :
  memoArray schema<>1%nat -> 1<=U slot<4611686018427387904 -> 0<=header<3 ->
  readWord (memoFreshMemory schema m slot epoch key1 key2 value count) (tier0 (memoArray schema)) (W header)=
  readWord m (tier0 (memoArray schema)) (W header).
Proof.
  intros Ctl Slot Header;unfold memoFreshMemory,memoFreshHead.
  rewrite read_word_set64_index by (apply memo_address_not_header;try assumption;lia).
  rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  repeat rewrite read_word_set64_index by (apply memo_address_not_header;try assumption;lia).
  reflexivity.
Qed.
Theorem memo_fresh_layout schema m slot epoch key1 key2 value count :
  memoArray schema<>1%nat -> 1<=U slot<4611686018427387904 ->
  memoStamp schema (memoFreshMemory schema m slot epoch key1 key2 value count)=memoStamp schema m /\
  memoBase schema (memoFreshMemory schema m slot epoch key1 key2 value count)=memoBase schema m /\
  memoCount schema (memoFreshMemory schema m slot epoch key1 key2 value count)=memoCount schema m /\
  memoSlots schema (memoFreshMemory schema m slot epoch key1 key2 value count)=memoSlots schema m.
Proof.
  intros Ctl Slot.
  assert (Stamp:memoStamp schema (memoFreshMemory schema m slot epoch key1 key2 value count)=memoStamp schema m).
  { unfold memoStamp;rewrite memo_fresh_control by (assumption || apply memo_control_successor_distinct);reflexivity. }
  split;[exact Stamp|];unfold memoBase,memoCount,memoSlots;rewrite Stamp.
  repeat rewrite memo_fresh_header by (try assumption;lia).
  unfold len64;rewrite memo_fresh_size;repeat split;reflexivity.
Qed.
Print Assumptions memo_fresh_layout.
End AguaLArenaMemoFreshFrame.
