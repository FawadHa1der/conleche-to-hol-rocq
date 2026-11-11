(** Complete actual sort-push calls preserve the physical interpretation
    of every level table, including open mode and both metadata tiers. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaSortLevelObservation.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaLevelGraph AguaLArenaLevelPhysical
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaSortLevelObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSortCallLevelFrame.
Local Opaque U W.
Theorem sort_call_preserves_levels graph p name fuel table state tier key j d values final :
  LevelObserved graph (heap state) -> U tier<2 -> TierLayout (constructorSchema CSort) (heap state) tier ->
  keyedProbe 17 (heap state) tier (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSort) 59 table) ->
  invoke p (exec p fuel) name [tier;key;j] state=Ok (values,final) ->
  LevelObserved graph (heap final).
Proof.
  intros Obs T Layout Probe Lookup Run.
  destruct (level_column_call_frame p name fuel (constructorSchema CSort) 59 table state tier key j d values final
    (constructor_schema_wf CSort) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    T Layout Probe Lookup Run) as [Bound Frame].
  eapply sort_frame_level_observed; eassumption.
Qed.
Print Assumptions sort_call_preserves_levels.
End AguaLArenaSortCallLevelFrame.
