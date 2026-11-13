(** Complete actual zero allocation preserves the finite level graph and all
    physical observations. Its footprint is the proved nullary append. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaAppend AguaLArenaColumnOtherObservations AguaLArenaHandleTagTable AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaLArenaNullaryCallFootprint AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction AguaLArenaZeroLevelObservation.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaStoreProbe AguaLArenaAppend AguaLArenaColumnOtherObservations AguaLArenaHandleTagTable AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical AguaLArenaNullaryCallFootprint AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction AguaLArenaZeroLevelObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaZeroCallConstruction.
Definition zeroAfter graph (scratch:bool) := appendLevelGraph graph scratch NodeZero (W 0)
  (decode (makeHandle (constructorSchema CZero) (if scratch then W 1 else W 0) (W 0))).
Local Opaque U W.
Theorem zero_call_constructs_persistent graph p name fuel growth state j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) false
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  count (constructorSchema CZero) (heap state) (W 0)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  LevelConstructed (zeroAfter graph false) /\ LevelObserved (zeroAfter graph false) (heap final) /\
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap final) false
    (zeroRows (persistentLevels (zeroAfter graph false))) (zeroRows (scratchLevels (zeroAfter graph false))).
Proof.
  intros Built Obs Store Probe Lookup Run.
  pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  destruct (nullary_call_footprint unit word LevelKind (constructorSchema CZero)
    (zeroRows (persistentLevels graph)) tt p name fuel growth state (W 0) j d values final
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CZero) eq_refl
    Persistent Layout0 Probe Lookup Run) as [Empty [Values [Memory Room]]].
  destruct (nullary_push_persistent unit word LevelKind (constructorSchema CZero) tt p name fuel growth state
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) j d values final (W 0)
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CZero) eq_refl Store Probe Lookup Run)
    as [_ [Locals Post]].
  split; [exact Empty|]; split; [exact Values|]; split; [exact Locals|]; split.
  - unfold zeroAfter; change (LevelConstructed (appendLevelGraph graph false NodeZero
      (physicalNodeMetadata arenaTagTable (heap state) NodeZero)
      (decode (makeHandle (constructorSchema CZero) (W 0) (W 0))))).
    apply constructed_append; [exact Built|exact Obs|exact I].
  - split.
    + unfold zeroAfter; rewrite <- with_zero_graph_persistent.
      eapply zero_frame_level_observed with (m:=heap state) (t:=W 0) (vs:=[W 0]) (j:=j) (i:=W 0) (q:=W 0) (on:=false); [|reflexivity|exact Obs|exact Post].
      rewrite Memory; intros a Col Slot; reflexivity.
    + exact Post.
Qed.
Print Assumptions zero_call_constructs_persistent.
Theorem zero_call_constructs_scratch graph p name fuel growth state j d values final on :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  count (constructorSchema CZero) (heap state) (W 1)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  LevelConstructed (zeroAfter graph true) /\ LevelObserved (zeroAfter graph true) (heap final) /\
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap final) on
    (zeroRows (persistentLevels (zeroAfter graph true))) (zeroRows (scratchLevels (zeroAfter graph true))).
Proof.
  intros Built Obs Store Probe Lookup Run.
  pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  destruct (nullary_call_footprint unit word LevelKind (constructorSchema CZero)
    (zeroRows (scratchLevels graph)) tt p name fuel growth state (W 1) j d values final
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CZero) eq_refl
    Scratch Layout1 Probe Lookup Run) as [Empty [Values [Memory Room]]].
  destruct (nullary_push_scratch unit word LevelKind (constructorSchema CZero) tt p name fuel growth state
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) on j d values final (W 0)
    ltac:(intro a; destruct a; reflexivity) (constructor_schema_wf CZero) eq_refl Store Probe Lookup Run)
    as [_ [Locals Post]].
  split; [exact Empty|]; split; [exact Values|]; split; [exact Locals|]; split.
  - unfold zeroAfter; change (LevelConstructed (appendLevelGraph graph true NodeZero
      (physicalNodeMetadata arenaTagTable (heap state) NodeZero)
      (decode (makeHandle (constructorSchema CZero) (W 1) (W 0))))).
    apply constructed_append; [exact Built|exact Obs|exact I].
  - split.
    + unfold zeroAfter; rewrite <- with_zero_graph_scratch.
      eapply zero_frame_level_observed with (m:=heap state) (t:=W 1) (vs:=[W 0]) (j:=j) (i:=W 0) (q:=W 0) (on:=on); [|reflexivity|exact Obs|exact Post].
      rewrite Memory; intros a Col Slot; reflexivity.
    + exact Post.
Qed.
Print Assumptions zero_call_constructs_scratch.
End AguaLArenaZeroCallConstruction.
