(** Actual triple push has the exact non-slot append footprint even when
    it performs full fingerprint growth; its index bound follows execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaTriplePushCode AguaLArenaTriplePushPrefix AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaProtectedGrowthTail AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Import ListNotations X64Words AguaL AguaLMapSource AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaSlots AguaLArenaAppend AguaLArenaAppendLayout AguaLArenaFindRenaming AguaLArenaGrowHash AguaLArenaGrowComplete
  AguaLArenaTriplePushCode AguaLArenaTriplePushPrefix AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLArenaProtectedAppend AguaLArenaProtectedGrowthTail AguaLArenaTripleExprLayout AguaLArenaTripleFindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaTriplePushProtected.
Local Opaque U W fnvPair.
Theorem triple_push_protected kind p fuel s r final : U (locals s 0)<2 ->
  TierLayout (constructorSchema(tripleExprConstructor kind)) (heap s) (locals s 0) ->
  U (locals s 4)<U (slotCount (tripleSlotArray kind) (heap s) (locals s 0)) ->
  step p (exec p fuel) (triplePushBody kind (mapS (lvF 6) (growCode (tripleSlotArray kind) Fingerprint))) s=Ok (r,final) ->
  ConstructorFrame(tripleExprConstructor kind) (heap s) (heap final).
Proof.
  intros Tier Layout Slot Run; unfold triplePushBody in Run.
  destruct (triple_push_prefix kind p (exec p fuel) _ s r final Run) as [mid [Memory [T [Index [Room Tail]]]]].
  assert (After:TierLayout (constructorSchema(tripleExprConstructor kind)) (heap mid) (locals mid 0)).
  { rewrite Memory,T; apply append_tier_layout; try assumption; apply constructor_schema_wf. }
  eapply store_frame_trans with (b:=heap mid).
  - rewrite Memory;apply append_constructor_frame;exact Tier.
  - exact (growth_tail_protected p fuel(tripleExprConstructor kind)6 5 tripleGrowCondition mid r final After Tail).
Qed.
Print Assumptions triple_push_protected.
End AguaLArenaTriplePushProtected.
