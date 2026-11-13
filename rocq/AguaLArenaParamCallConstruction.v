(** Complete actual parameter allocation appends its stored name handle and
    preserves every level table observation through real optional growth. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordCallFrame AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction AguaLArenaParamLevelObservation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke AguaLArenaWordCallFrame AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction AguaLArenaParamLevelObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaParamCallConstruction.
Definition paramAfter graph m (scratch:bool) key :=
  let tier := if scratch then W 1 else W 0 in
  appendLevelGraph graph scratch (NodeParam key) (W 1)
    (decode (makeHandle (constructorSchema CParam) tier (count (constructorSchema CParam) m tier))).
Local Opaque U W.
Theorem param_call_constructs_persistent graph p name fuel state key j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) false
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe 15 (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CParam) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema CParam) (heap state) (W 0))<nodeCapacity (constructorSchema CParam) /\
  LevelConstructed (paramAfter graph (heap state) false key) /\
  LevelObserved (paramAfter graph (heap state) false key) (heap final) /\
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap final) false
    (paramRows (persistentLevels (paramAfter graph (heap state) false key)))
    (paramRows (scratchLevels (paramAfter graph (heap state) false key))).
Proof.
  intros Built Obs Store Probe Lookup Run.
  pose proof Store as [_ [_ [_ [_ [Layout _]]]]].
  destruct (word_call_frame p name fuel (constructorSchema CParam) state (W 0) key j d values final
    (constructor_schema_wf CParam) eq_refl eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (word_push_persistent p name fuel word LevelKind (constructorSchema CParam) state key j d (W 1) values final
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph))
    (constructor_schema_wf CParam) eq_refl Store Probe Lookup Run) as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold paramAfter; change (LevelConstructed (appendLevelGraph graph false (NodeParam key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeParam key))
      (decode (makeHandle (constructorSchema CParam) (W 0) (count (constructorSchema CParam) (heap state) (W 0)))))).
    apply constructed_append; [exact Built|exact Obs|exact I].
  - split.
    + unfold paramAfter; rewrite <- with_param_graph_persistent.
      eapply param_frame_level_observed with (m:=heap state) (t:=W 0) (vs:=[key]) (j:=j)
        (i:=count (constructorSchema CParam) (heap state) (W 0)) (q:=key) (on:=false);
        [intros a Col Slot; exact (Frame a Slot)|reflexivity|exact Obs|exact Post].
    + exact Post.
Qed.
Print Assumptions param_call_constructs_persistent.
Theorem param_call_constructs_scratch graph p name fuel state key j d values final on :
  LevelConstructed graph -> LevelObserved graph (heap state) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe 15 (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CParam) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema CParam) (heap state) (W 1))<nodeCapacity (constructorSchema CParam) /\
  LevelConstructed (paramAfter graph (heap state) true key) /\
  LevelObserved (paramAfter graph (heap state) true key) (heap final) /\
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap final) on
    (paramRows (persistentLevels (paramAfter graph (heap state) true key)))
    (paramRows (scratchLevels (paramAfter graph (heap state) true key))).
Proof.
  intros Built Obs Store Probe Lookup Run.
  pose proof Store as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (word_call_frame p name fuel (constructorSchema CParam) state (W 1) key j d values final
    (constructor_schema_wf CParam) eq_refl eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (word_push_scratch p name fuel word LevelKind (constructorSchema CParam) state key j d (W 1) values final
    on (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph))
    (constructor_schema_wf CParam) eq_refl Store Probe Lookup Run) as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold paramAfter; change (LevelConstructed (appendLevelGraph graph true (NodeParam key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeParam key))
      (decode (makeHandle (constructorSchema CParam) (W 1) (count (constructorSchema CParam) (heap state) (W 1)))))).
    apply constructed_append; [exact Built|exact Obs|exact I].
  - split.
    + unfold paramAfter; rewrite <- with_param_graph_scratch.
      eapply param_frame_level_observed with (m:=heap state) (t:=W 1) (vs:=[key]) (j:=j)
        (i:=count (constructorSchema CParam) (heap state) (W 1)) (q:=key) (on:=on);
        [intros a Col Slot; exact (Frame a Slot)|reflexivity|exact Obs|exact Post].
    + exact Post.
Qed.
Print Assumptions param_call_constructs_scratch.
End AguaLArenaParamCallConstruction.
