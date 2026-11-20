(** Complete actual packed-pair pushes expose the appendRecord footprint on every
    non-slot array, including exact CTL counts and all unrelated columns. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPackedPushCode AguaLArenaPackedPushPrefix AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaGrowthKindProtected.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSlots AguaLArenaRelation AguaLArenaAppend AguaLArenaAppendContracts AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete AguaLArenaPackedPushCode AguaLArenaPackedPushPrefix AguaLArenaSchemas AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaGrowthKindProtected.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPackedPushProtected.
Local Opaque U W.
Theorem packed_push_protected p fuel c s r final :
  recordWidth (constructorSchema c)=W 1 -> U (locals s 0)<2 ->
  TierLayout (constructorSchema c) (heap s) (locals s 0) ->
  U (locals s 3)<U (slotCount (slotArray (constructorSchema c)) (heap s) (locals s 0)) ->
  step p (exec p fuel) (packedPushBody (recordArray (constructorSchema c)) (slotArray (constructorSchema c))
    (countAddress (constructorSchema c)) (W(nodeCapacity(constructorSchema c))) (mapS (lvF 5) (growCode (slotArray (constructorSchema c)) ExactPair))) s=Ok (r,final) ->
  ConstructorFrame c (heap s) (heap final).
Proof.
  intros Width Tier Layout Slot Run; unfold packedPushBody in Run.
  destruct (packed_push_prefix p (exec p fuel) (constructorSchema c)(W(nodeCapacity(constructorSchema c))) _ s r final (constructor_schema_wf c) Width
    ltac:(unfold nodeCapacity;destruct(wideRecords(constructorSchema c));reflexivity) Run)
    as [mid [Memory [T [KeyA [KeyB [J [Index [Room Tail]]]]]]]].
  assert (After:TierLayout (constructorSchema c) (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; try assumption; apply constructor_schema_wf. }
  eapply store_frame_trans with (b:=heap mid).
  - rewrite Memory; apply append_constructor_frame; exact Tier.
  - exact (growth_kind_protected p fuel c ExactPair 5 4 packedGrowCondition mid r final After Tail).
Qed.
Print Assumptions packed_push_protected.
End AguaLArenaPackedPushProtected.
