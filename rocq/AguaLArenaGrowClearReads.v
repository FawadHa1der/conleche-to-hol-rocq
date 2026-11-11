(** Header and array-size observations after the proved clearing prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLBceState AguaLStackFrames AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaRelation
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowZeroEffect AguaLArenaGrowClear.
Import ListNotations X64Words AguaL AguaLBceState AguaLStackFrames AguaLArenaMemory
  AguaLArenaSchema AguaLArenaSlots AguaLArenaSchemaArrays AguaLArenaRelation
  AguaLArenaGrowHeadCode AguaLArenaGrowHeadState AguaLArenaGrowZeroEffect AguaLArenaGrowClear.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaGrowClearReads.
Local Opaque U W add mul sub.
Lemma grow_head_memory sa s : heap (growHeadState sa s)=
  set64 (heap s) (tierA sa (locals s 0)) (W 0)
    (sub (mul (slotCount sa (heap s) (locals s 0)) (W 2)) (W 8)).
Proof. reflexivity. Qed.
Theorem clear_before schema s t a q : ClearPost schema s t ->
  U q<U (slotOffset (slotArray schema) (heap s) (locals s 0))+2+
    2*U (slotCount (slotArray schema) (heap s) (locals s 0)) ->
  readWord (heap t) a q=readWord (heap (growHeadState (slotArray schema) s)) a q.
Proof.
  intros [_ [_ [_ [Bytes Globals Sizes Read]]]] Before; rewrite Read; unfold inRange.
  rewrite (proj2 (Z.leb_gt _ _) Before); destruct (tierEq a (tierA (slotArray schema) (locals s 0))); reflexivity.
Qed.
Theorem clear_sizes schema s t a : ClearPost schema s t ->
  List.length (words (heap t) a)=List.length (words (heap s) a).
Proof.
  intros [_ [_ [_ [Bytes Globals Sizes Read]]]]; rewrite Sizes,grow_head_memory,size_set64; reflexivity.
Qed.
Theorem clear_header schema s t : TierLayout schema (heap s) (locals s 0) -> ClearPost schema s t ->
  slotCount (slotArray schema) (heap t) (locals s 0)=mul (slotCount (slotArray schema) (heap s) (locals s 0)) (W 2) /\
  slotOffset (slotArray schema) (heap t) (locals s 0)=slotOffset (slotArray schema) (heap s) (locals s 0).
Proof.
  intros [Len [Positive [Multiple [Room Persistent]]]] Post.
  pose proof (U_range (slotOffset (slotArray schema) (heap s) (locals s 0))) as Off.
  assert (Zero:bound (W 0) (words (heap s) (tierA (slotArray schema) (locals s 0)))=true).
  { unfold bound; rewrite zero_unsigned; apply Z.ltb_lt; lia. }
  split.
  - unfold slotCount at 1; rewrite (clear_before schema s t (tierA (slotArray schema) (locals s 0)) (W 0) Post) by (rewrite zero_unsigned; lia).
    rewrite grow_head_memory,read_word_set64,tier_eq_refl,eqb_refl,Zero; cbn [andb].
    apply sub_add_restore.
  - unfold slotOffset at 1; rewrite (clear_before schema s t (tierA (slotArray schema) (locals s 0)) (W 1) Post) by (rewrite one_unsigned; lia).
    rewrite grow_head_memory,read_word_set64_index; [reflexivity|].
    intro Same; apply (f_equal U) in Same; rewrite zero_unsigned,one_unsigned in Same; discriminate.
Qed.
Print Assumptions clear_header.
End AguaLArenaGrowClearReads.
