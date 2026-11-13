(** Complete actual word pushes expose the appendRecord footprint on every
    non-slot array, including exact CTL counts and all unrelated columns. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushPrefix AguaLArenaWordTailArrays.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushPrefix AguaLArenaWordTailArrays.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushFrame.
Local Opaque U W.
Theorem word_push_frame p fuel schema s r final :
  SchemaWF schema -> recordWidth schema=W 1 -> U (locals s 0)<2 ->
  TierLayout schema (heap s) (locals s 0) ->
  U (locals s 2)<U (slotCount (slotArray schema) (heap s) (locals s 0)) ->
  step p (exec p fuel) (wordPushBody (recordArray schema) (slotArray schema) (countAddress schema)
    (mapS (lvF 4) (growCode (slotArray schema) ExactWord))) s=Ok (r,final) ->
  U (count schema (heap s) (locals s 0))<nodeCapacity schema /\
  forall a,arr a<>slotArray schema ->
  words (heap final) a=words (appendRecord schema (heap s) (locals s 0) [locals s 1] (locals s 2)
    (count schema (heap s) (locals s 0)) (locals s 1)) a.
Proof.
  intros WF Width Tier Layout Slot Run; unfold wordPushBody in Run.
  destruct (word_push_prefix p (exec p fuel) schema _ s r final WF Width Run)
    as [mid [Memory [T [Key [J [Index [Room Tail]]]]]]].
  assert (After:TierLayout schema (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; assumption. }
  split; [exact (proj1 Room)|].
  intros a A; rewrite (word_growth_tail_arrays p fuel schema wordGrowCondition mid r final WF After Tail a A).
  now rewrite Memory.
Qed.
Print Assumptions word_push_frame.
End AguaLArenaWordPushFrame.
