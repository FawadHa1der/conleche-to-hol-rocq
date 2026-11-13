(** Exact packed-column append/growth footprint and capacity bound. The
    representation is the real packed 32-bit pair written by the source. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaAppendContracts
  AguaLArenaPackKey AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushPrefix AguaLArenaPackedTailFrames.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaAppendContracts AguaLArenaPackKey AguaLArenaFindRenaming
  AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedPushPrefix AguaLArenaPackedTailFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaColumnPackedFrames.
Local Opaque U W.
Theorem column_packed_frames p fuel schema cap col s r final :
  SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  U (locals s 0)<2 -> TierLayout schema (heap s) (locals s 0) ->
  U (locals s 3)<U (slotCount (slotArray schema) (heap s) (locals s 0)) ->
  step p (exec p fuel) (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
    (mapS (lvF 10) (growCode (slotArray schema) ExactPair))) s=Ok (r,final) ->
  U (count schema (heap s) (locals s 0))<nodeCapacity schema /\
  forall a,arr a<>col -> arr a<>slotArray schema ->
  words (heap final) a=words (appendRecord schema (heap s) (locals s 0) [packKey (locals s 1) (locals s 2)] (locals s 3)
    (count schema (heap s) (locals s 0)) (packKey (locals s 1) (locals s 2))) a.
Proof.
  intros WF Width Cap C R S Tier Layout Slot Run; unfold columnPackedPushBody in Run.
  destruct (column_packed_push_prefix p (exec p fuel) schema cap col _ s r final WF Width Cap Run)
    as [mid [Memory [T [A [B [J [Index [Column [Room Tail]]]]]]]]].
  split; [exact (proj1 Room)|].
  assert (After:TierLayout schema (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; assumption. }
  intros a Different Slots; rewrite (packed_tail_other_arrays p fuel schema col columnPackedGrowCondition mid r final
    WF C R S After Tail a Different Slots); now rewrite Memory.
Qed.
Print Assumptions column_packed_frames.
End AguaLArenaColumnPackedFrames.
