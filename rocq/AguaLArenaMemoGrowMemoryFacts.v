(** The actual grown-header/count writes preserve every nonheader record
    and every control word except the separate live-count word. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoRecordGeometry AguaLArenaMemoFreshMemory AguaLArenaMemoGrowModel.
Import X64Words AguaL AguaLBceState AguaLArenaMemory AguaLArenaMemoLayout
  AguaLArenaMemoGeometry AguaLArenaMemoRecordGeometry AguaLArenaMemoFreshMemory AguaLArenaMemoGrowModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaMemoGrowMemoryFacts.
Local Opaque U W add mul.
Theorem memo_grow_memory_size schema m epoch base count live a :
  List.length (words (memoGrowMemory schema m epoch base count live) a)=List.length (words m a).
Proof. unfold memoGrowMemory;repeat rewrite size_set64;reflexivity. Qed.
Theorem memo_grow_memory_control schema m epoch base count live index : memoArray schema<>1%nat ->
  add (memoControl schema) (W 1)<>index ->
  readWord (memoGrowMemory schema m epoch base count live) (tier0 1) index=readWord m (tier0 1) index.
Proof.
  intros Ctl Different;unfold memoGrowMemory;rewrite read_word_set64_index by exact Different.
  repeat rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence);reflexivity.
Qed.
Theorem memo_grow_memory_record schema m epoch base count live j field : memoArray schema<>1%nat ->
  1<=U j<4611686018427387904 -> 0<=field<4 ->
  readWord (memoGrowMemory schema m epoch base count live) (tier0 (memoArray schema)) (memoAddress j field)=
  readWord m (tier0 (memoArray schema)) (memoAddress j field).
Proof.
  intros Ctl J Field;unfold memoGrowMemory.
  rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  rewrite read_word_set64_index by (intro Equal;apply (memo_address_not_header j field 2 J Field ltac:(lia));symmetry;exact Equal).
  rewrite read_word_set64_index by (intro Equal;apply (memo_address_not_header j field 1 J Field ltac:(lia));symmetry;exact Equal).
  rewrite read_word_set64_index by (intro Equal;apply (memo_address_not_header j field 0 J Field ltac:(lia));symmetry;exact Equal).
  reflexivity.
Qed.
Theorem memo_grow_memory_header schema m epoch base count live field : memoArray schema<>1%nat ->
  0<=field<3 -> (forall index,0<=index<3 -> bound (W index) (words m (tier0 (memoArray schema)))=true) ->
  readWord (memoGrowMemory schema m epoch base count live) (tier0 (memoArray schema)) (W field)=
    if Z.eqb field 0 then epoch else if Z.eqb field 1 then base else count.
Proof.
  intros Ctl Field Bounds;unfold memoGrowMemory.
  rewrite read_word_set64_other by (intro Equal;apply (f_equal arr) in Equal;cbn [arr tier0] in Equal;congruence).
  assert (Cases:field=0 \/ field=1 \/ field=2) by lia;destruct Cases as [Zero|[One|Two]];subst field;cbn [Z.eqb].
  - rewrite read_word_set64_index by (intro E;apply (f_equal U) in E;rewrite !U_W in E;discriminate).
    rewrite read_word_set64_index by (intro E;apply (f_equal U) in E;rewrite !U_W in E;discriminate).
    apply memo_write_self;apply Bounds;lia.
  - rewrite read_word_set64_index by (intro E;apply (f_equal U) in E;rewrite !U_W in E;discriminate).
    apply memo_write_self;unfold bound;rewrite size_set64;apply Bounds;lia.
  - apply memo_write_self;unfold bound;repeat rewrite size_set64;apply Bounds;lia.
Qed.
Print Assumptions memo_grow_memory_record.
Print Assumptions memo_grow_memory_header.
End AguaLArenaMemoGrowMemoryFacts.
