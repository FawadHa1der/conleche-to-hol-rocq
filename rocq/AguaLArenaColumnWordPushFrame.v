(** A complete successful source column push exposes its physical append
    on every non-column/non-slot array, including the exact CTL contents. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash
  AguaLArenaGrowComplete AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix AguaLArenaColumnTailFrames.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaColumnWordPushCode AguaLArenaColumnWordPushPrefix AguaLArenaColumnTailFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnWordPushFrame.
Local Opaque U W.
Theorem column_word_push_frame p fuel schema col s r final :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  U (locals s 0)<2 -> TierLayout schema (heap s) (locals s 0) ->
  U (locals s 2)<U (slotCount (slotArray schema) (heap s) (locals s 0)) ->
  step p (exec p fuel) (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
    (mapS (lvF 8) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  forall a,arr a<>col -> arr a<>slotArray schema ->
  words (heap final) a=words (appendRecord schema (heap s) (locals s 0) [locals s 1] (locals s 2)
    (count schema (heap s) (locals s 0)) (locals s 1)) a.
Proof.
  intros WF Width C R S Tier Layout Slot Run; unfold columnWordPushBody in Run.
  destruct (column_word_push_prefix p (exec p fuel) schema col _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Column [Room Tail]]]]]]]].
  assert (After:TierLayout schema (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; assumption. }
  intros a A B; rewrite (column_tail_other_arrays p fuel schema col columnWordGrowCondition mid r final
    WF C R S After Tail a A B); now rewrite Memory.
Qed.
Print Assumptions column_word_push_frame.
End AguaLArenaColumnWordPushFrame.
