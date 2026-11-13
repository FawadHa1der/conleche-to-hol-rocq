(** Exact observations after a memo value-only update. All stamps, keys,
    header words and region bounds are preserved under actual word wrapping. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLHeapWrites AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoGeometry.
Import ListNotations X64Words AguaL AguaLHeapWrites AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoRelation AguaLArenaMemoGeometry.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoValueWrite.
Definition memoSetValue schema m slot value := set64 m (tier0 (memoArray schema)) (memoAddress slot 3) value.
Local Opaque U W.
Lemma memo_value_write_control schema m slot value index : memoArray schema<>1%nat ->
  readWord (memoSetValue schema m slot value) (tier0 1) index=readWord m (tier0 1) index.
Proof. intro Other;unfold memoSetValue;apply read_word_set64_other;intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence. Qed.
Lemma memo_value_write_header schema m slot value field : 0<=field<3 ->
  readWord (memoSetValue schema m slot value) (tier0 (memoArray schema)) (W field)=readWord m (tier0 (memoArray schema)) (W field).
Proof. intro Field;unfold memoSetValue;apply read_word_set64_index,memo_value_not_header;exact Field. Qed.
Lemma memo_value_write_stamp schema m slot value j :
  memoSlotStamp schema (memoSetValue schema m slot value) j=memoSlotStamp schema m j.
Proof.
  unfold memoSlotStamp,memoSetValue;apply read_word_set64_index.
  rewrite <- (add_zero (mul j (W 4)));apply memo_value_not_field;lia.
Qed.
Lemma memo_value_write_key1 schema m slot value j :
  memoKey1 schema (memoSetValue schema m slot value) j=memoKey1 schema m j.
Proof. unfold memoKey1,memoSetValue;apply read_word_set64_index,memo_value_not_field;lia. Qed.
Lemma memo_value_write_key2 schema m slot value j :
  memoKey2 schema (memoSetValue schema m slot value) j=memoKey2 schema m j.
Proof. unfold memoKey2,memoSetValue;apply read_word_set64_index,memo_value_not_field;lia. Qed.
Lemma memo_value_write_size schema m slot value a :
  List.length (words (memoSetValue schema m slot value) a)=List.length (words m a).
Proof. unfold memoSetValue;apply size_set64. Qed.
Theorem memo_value_write_layout schema m slot value : memoArray schema<>1%nat ->
  memoStamp schema (memoSetValue schema m slot value)=memoStamp schema m /\
  memoBase schema (memoSetValue schema m slot value)=memoBase schema m /\
  memoCount schema (memoSetValue schema m slot value)=memoCount schema m /\
  memoSlots schema (memoSetValue schema m slot value)=memoSlots schema m.
Proof.
  intro Other;assert (Stamp:memoStamp schema (memoSetValue schema m slot value)=memoStamp schema m).
  { unfold memoStamp;rewrite memo_value_write_control by exact Other;reflexivity. }
  split;[exact Stamp|];unfold memoBase,memoCount,memoSlots;rewrite Stamp,!memo_value_write_header by lia.
  unfold len64;rewrite memo_value_write_size;repeat split;reflexivity.
Qed.
Theorem memo_value_write_region schema m slot value : memoArray schema<>1%nat ->
  MemoRegionOK schema m -> MemoRegionOK schema (memoSetValue schema m slot value).
Proof.
  intros Other Region;destruct (memo_value_write_layout schema m slot value Other) as [Stamp [Base [Count Slots]]].
  unfold MemoRegionOK;rewrite Stamp,Base,Count,Slots,memo_value_write_header by lia.
  setoid_rewrite memo_value_write_stamp;exact Region.
Qed.
Theorem memo_value_write_same schema m slot value :
  bound (memoAddress slot 3) (words m (tier0 (memoArray schema)))=true ->
  memoValue schema (memoSetValue schema m slot value) slot=value.
Proof.
  intro Bound;unfold memoValue,memoSetValue;rewrite read_word_set64,tierEq_self,X64Words.eqb_refl,Bound;reflexivity.
Qed.
Theorem memo_value_write_other schema m slot value j : U slot<4611686018427387904 -> U j<4611686018427387904 -> slot<>j ->
  memoValue schema (memoSetValue schema m slot value) j=memoValue schema m j.
Proof.
  intros Slot J Different;unfold memoValue,memoSetValue;apply read_word_set64_index.
  intro Equal;apply Different,memo_value_injective;assumption.
Qed.
Print Assumptions memo_value_write_region.
Print Assumptions memo_value_write_other.
End AguaLArenaMemoValueWrite.
