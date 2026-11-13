(** Complete actual word pushes expose the appendRecord footprint on every
    non-slot array, including exact CTL counts and all unrelated columns. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushPrefix AguaLArenaWordTailArrays AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaGrowthKindProtected.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaWordPushCode AguaLArenaWordPushPrefix AguaLArenaWordTailArrays AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaGrowthKindProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaWordPushProtected.
Local Opaque U W.
Theorem word_push_protected p fuel c s r final :
  recordWidth (constructorSchema c)=W 1 -> U (locals s 0)<2 ->
  TierLayout (constructorSchema c) (heap s) (locals s 0) ->
  U (locals s 2)<U (slotCount (slotArray (constructorSchema c)) (heap s) (locals s 0)) ->
  step p (exec p fuel) (wordPushBody (recordArray (constructorSchema c)) (slotArray (constructorSchema c))
    (countAddress (constructorSchema c)) (mapS (lvF 4) (growCode (slotArray (constructorSchema c)) ExactWord))) s=Ok (r,final) ->
  ConstructorFrame c (heap s) (heap final).
Proof.
  intros Width Tier Layout Slot Run; unfold wordPushBody in Run.
  destruct (word_push_prefix p (exec p fuel) (constructorSchema c) _ s r final (constructor_schema_wf c) Width Run)
    as [mid [Memory [T [Key [J [Index [Room Tail]]]]]]].
  assert (After:TierLayout (constructorSchema c) (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; try assumption; apply constructor_schema_wf. }
  eapply store_frame_trans with (b:=heap mid).
  - rewrite Memory; apply append_constructor_frame; exact Tier.
  - exact (growth_kind_protected p fuel c ExactWord 4 3 wordGrowCondition mid r final After Tail).
Qed.
Print Assumptions word_push_protected.
End AguaLArenaWordPushProtected.
