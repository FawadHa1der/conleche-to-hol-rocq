(** Actual numeric push has the exact non-slot append footprint even when
    it performs full fingerprint growth; its index bound follows execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaNumberPushCode AguaLArenaNumberPushPrefix AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaProtectedGrowthTail.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaNumberPushCode AguaLArenaNumberPushPrefix AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaProtectedGrowthTail.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushProtected.
Local Opaque U W fnvPair.
Theorem number_push_protected p fuel s r final : U (locals s 0)<2 ->
  TierLayout (constructorSchema CNum) (heap s) (locals s 0) ->
  U (locals s 3)<U (slotCount 38 (heap s) (locals s 0)) ->
  step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint))) s=Ok (r,final) ->
  ConstructorFrame CNum (heap s) (heap final).
Proof.
  intros Tier Layout Slot Run; unfold numberPushBody in Run.
  destruct (number_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  assert (After:TierLayout (constructorSchema CNum) (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; try assumption; apply constructor_schema_wf. }
  eapply store_frame_trans with (b:=heap mid).
  - rewrite Memory;apply append_constructor_frame;exact Tier.
  - exact (growth_tail_protected p fuel CNum 5 4 numberGrowCondition mid r final After Tail).
Qed.
Print Assumptions number_push_protected.
End AguaLArenaNumberPushProtected.
