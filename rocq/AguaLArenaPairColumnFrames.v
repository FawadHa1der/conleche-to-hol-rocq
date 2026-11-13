(** Complete two-child metadata calculation followed by packed append and
    actual growth exposes the exact count bound and physical array footprint. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots
  AguaLArenaRelation AguaLArenaAppend AguaLArenaPackKey AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaPairColumnCode AguaLArenaPairColumnRead AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedFrames.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation
  AguaLArenaAppend AguaLArenaPackKey AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaPairColumnCode AguaLArenaPairColumnRead AguaLArenaColumnPackedPushCode AguaLArenaColumnPackedFrames.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPairColumnFrames.
Local Opaque U W.
Theorem pair_column_frames p fuel schema cap col table s r final :
  SchemaWF schema -> recordWidth schema=W 1 -> U cap=nodeCapacity schema ->
  col<>1%nat -> col<>recordArray schema -> col<>slotArray schema ->
  U (locals s 0)<2 -> TierLayout schema (heap s) (locals s 0) ->
  U (locals s 3)<U (slotCount (slotArray schema) (heap s) (locals s 0)) ->
  step p (exec p fuel) (Seq (pairColumnRead table)
    (columnPackedPushBody (recordArray schema) (slotArray schema) (countAddress schema) cap col
      (mapS (lvF 10) (growCode (slotArray schema) ExactPair)))) s=Ok (r,final) ->
  U (count schema (heap s) (locals s 0))<nodeCapacity schema /\
  forall a,arr a<>col -> arr a<>slotArray schema ->
  words (heap final) a=words (appendRecord schema (heap s) (locals s 0) [packKey (locals s 1) (locals s 2)] (locals s 3)
    (count schema (heap s) (locals s 0)) (packKey (locals s 1) (locals s 2))) a.
Proof.
  intros WF Width Cap C R S Tier Layout Slot Run.
  destruct (pair_column_then p fuel table _ s r final Run) as [mid [Memory [Value [Frame Tail]]]].
  destruct (column_packed_frames p fuel schema cap col mid r final WF Width Cap C R S
    ltac:(rewrite Frame by lia; exact Tier)
    ltac:(rewrite Memory,Frame by lia; exact Layout)
    ltac:(rewrite Memory,!Frame by lia; exact Slot) Tail) as [Bound Arrays].
  rewrite Memory,(Frame 0%nat ltac:(lia)) in Bound; split; [exact Bound|].
  intros a A B; rewrite (Arrays a A B).
  now rewrite Memory,(Frame 0%nat ltac:(lia)),(Frame 1%nat ltac:(lia)),(Frame 2%nat ltac:(lia)),(Frame 3%nat ltac:(lia)).
Qed.
Print Assumptions pair_column_frames.
End AguaLArenaPairColumnFrames.
