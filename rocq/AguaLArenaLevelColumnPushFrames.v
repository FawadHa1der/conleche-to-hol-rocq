(** Complete inline metadata computation plus source append and growth:
    preserve every non-slot/non-column array and retain the exact index bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaAppend AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead AguaLArenaColumnWordPushCode
  AguaLArenaColumnWordPushBounds AguaLArenaColumnWordPushFrame.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaAppend AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaLevelColumnCode AguaLArenaLevelColumnRead AguaLArenaColumnWordPushCode
  AguaLArenaColumnWordPushBounds AguaLArenaColumnWordPushFrame.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaLevelColumnPushFrames.
Local Opaque U W.
Theorem level_column_push_frames p fuel schema col table s r final :
  SchemaWF schema -> recordWidth schema=W 1 -> col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  U (locals s 0)<2 -> TierLayout schema (heap s) (locals s 0) ->
  U (locals s 2)<U (slotCount (slotArray schema) (heap s) (locals s 0)) ->
  step p (exec p fuel) (Seq (levelColumnRead table)
    (columnWordPushBody (recordArray schema) (slotArray schema) (countAddress schema) col
      (mapS (lvF 8) (growCode (slotArray schema) ExactWord)))) s=Ok (r,final) ->
  U (count schema (heap s) (locals s 0))<nodeCapacity schema /\
  forall a,arr a<>col -> arr a<>slotArray schema ->
  words (heap final) a=words (appendRecord schema (heap s) (locals s 0) [locals s 1] (locals s 2)
    (count schema (heap s) (locals s 0)) (locals s 1)) a.
Proof.
  intros WF Width C R S Tier Layout Slot Run.
  destruct (level_column_then p (exec p fuel) table _ s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  pose proof (column_word_push_index_bound p (exec p fuel) schema col _ mid r final WF Width Tail) as Bound.
  rewrite Memory,(Frame 0%nat ltac:(lia)) in Bound; split; [exact Bound|].
  intros a A B; rewrite (column_word_push_frame p fuel schema col mid r final WF Width C R S
    ltac:(rewrite Frame by lia; exact Tier)
    ltac:(rewrite Memory,Frame by lia; exact Layout)
    ltac:(rewrite Memory,!Frame by lia; exact Slot) Tail a A B).
  now rewrite Memory,(Frame 0%nat ltac:(lia)),(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)).
Qed.
Print Assumptions level_column_push_frames.
End AguaLArenaLevelColumnPushFrames.
