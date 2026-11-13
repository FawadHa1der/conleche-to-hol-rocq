(** Actual string push has the exact non-slot append footprint even when
    it performs full fingerprint growth; its index bound follows execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringTailArrays.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaStringPushCode AguaLArenaStringPushPrefix AguaLArenaStringTailArrays.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaStringPushFrame.
Local Opaque U W fnvPair.
Theorem string_push_frame p fuel s r final : U (locals s 0)<2 ->
  TierLayout (constructorSchema CStr) (heap s) (locals s 0) ->
  U (locals s 5)<U (slotCount 36 (heap s) (locals s 0)) ->
  step p (exec p fuel) (stringPushBody (mapS (lvF 7) (growCode 36 Fingerprint))) s=Ok (r,final) ->
  U (count (constructorSchema CStr) (heap s) (locals s 0))<67108864 /\
  forall a,arr a<>36%nat -> words (heap final) a=
    words (appendRecord (constructorSchema CStr) (heap s) (locals s 0) [locals s 1;locals s 2;locals s 3;locals s 4]
      (locals s 5) (count (constructorSchema CStr) (heap s) (locals s 0)) (locals s 4)) a.
Proof.
  intros Tier Layout Slot Run; unfold stringPushBody in Run.
  destruct (string_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  assert (After:TierLayout (constructorSchema CStr) (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; try assumption; apply constructor_schema_wf. }
  split; [exact (proj1 Room)|].
  intros a A; rewrite (string_growth_tail_arrays p fuel (constructorSchema CStr) stringGrowCondition mid r final
    (constructor_schema_wf CStr) After Tail a A); now rewrite Memory.
Qed.
Print Assumptions string_push_frame.
End AguaLArenaStringPushFrame.
