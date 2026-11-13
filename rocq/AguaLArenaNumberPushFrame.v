(** Actual numeric push has the exact non-slot append footprint even when
    it performs full fingerprint growth; its index bound follows execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaNumberPushCode AguaLArenaNumberPushPrefix AguaLArenaNumberTailArrays.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaNumberPushCode AguaLArenaNumberPushPrefix AguaLArenaNumberTailArrays.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNumberPushFrame.
Local Opaque U W fnvPair.
Theorem number_push_frame p fuel s r final : U (locals s 0)<2 ->
  TierLayout (constructorSchema CNum) (heap s) (locals s 0) ->
  U (locals s 3)<U (slotCount 38 (heap s) (locals s 0)) ->
  step p (exec p fuel) (numberPushBody (mapS (lvF 5) (growCode 38 Fingerprint))) s=Ok (r,final) ->
  U (count (constructorSchema CNum) (heap s) (locals s 0))<67108864 /\
  forall a,arr a<>38%nat -> words (heap final) a=
    words (appendRecord (constructorSchema CNum) (heap s) (locals s 0) [locals s 1;locals s 2]
      (locals s 3) (count (constructorSchema CNum) (heap s) (locals s 0)) (fnvPair (locals s 1) (locals s 2))) a.
Proof.
  intros Tier Layout Slot Run; unfold numberPushBody in Run.
  destruct (number_push_prefix p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  assert (After:TierLayout (constructorSchema CNum) (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; try assumption; apply constructor_schema_wf. }
  split; [exact (proj1 Room)|].
  intros a A; rewrite (number_growth_tail_arrays p fuel (constructorSchema CNum) numberGrowCondition mid r final
    (constructor_schema_wf CNum) After Tail a A); now rewrite Memory.
Qed.
Print Assumptions number_push_frame.
End AguaLArenaNumberPushFrame.
