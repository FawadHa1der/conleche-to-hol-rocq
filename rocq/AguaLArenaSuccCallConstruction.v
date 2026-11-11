(** Complete actual successor-push calls extend the finite level construction
    and preserve its full physical observation, including the other tables. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke
  AguaLArenaLevelColumnCallFrame AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical AguaLArenaLevelPhysicalAppend
  AguaLArenaLevelConstruction AguaLArenaSuccLevelObservation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode AguaLArenaLevelColumnPushInvoke
  AguaLArenaLevelColumnCallFrame AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical AguaLArenaLevelPhysicalAppend
  AguaLArenaLevelConstruction AguaLArenaSuccLevelObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaSuccCallConstruction.
Definition succAfter graph m (scratch:bool) key :=
  let tier := if scratch then W 1 else W 0 in
  appendLevelGraph graph scratch (NodeSucc key) (levelHasParam arenaTagTable m key)
    (decode (makeHandle (constructorSchema CSucc) tier (count (constructorSchema CSucc) m tier))).
Local Opaque U W.
Theorem succ_call_constructs_persistent graph p name fuel state key j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelPresent graph key ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) false
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CSucc) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema CSucc) (heap state) (W 0))<nodeCapacity (constructorSchema CSucc) /\
  LevelConstructed (succAfter graph (heap state) false key) /\
  LevelObserved (succAfter graph (heap state) false key) (heap final).
Proof.
  intros Built Obs Child Store Probe Lookup Run.
  pose proof (proj1 Store) as [_ [_ [_ [_ [Layout _]]]]].
  destruct (level_column_call_frame p name fuel (constructorSchema CSucc) 55 arenaTagTable state (W 0) key j d values final
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (level_column_push_persistent p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state key j d values final
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) (constructor_schema_wf CSucc)
    eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Store Probe Lookup Run) as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold succAfter; change (LevelConstructed (appendLevelGraph graph false (NodeSucc key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeSucc key))
      (decode (makeHandle (constructorSchema CSucc) (W 0) (count (constructorSchema CSucc) (heap state) (W 0)))))).
    apply constructed_append; assumption.
  - unfold succAfter; rewrite <- with_succ_graph_persistent.
    eapply succ_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
Qed.
Theorem succ_call_constructs_scratch graph p name fuel state key j d values final on :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelPresent graph key ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CSucc) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema CSucc) (heap state) (W 1))<nodeCapacity (constructorSchema CSucc) /\
  LevelConstructed (succAfter graph (heap state) true key) /\
  LevelObserved (succAfter graph (heap state) true key) (heap final).
Proof.
  intros Built Obs Child Store Probe Lookup Run.
  pose proof (proj1 Store) as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (level_column_call_frame p name fuel (constructorSchema CSucc) 55 arenaTagTable state (W 1) key j d values final
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (level_column_push_scratch p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state key j d values final on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) (constructor_schema_wf CSucc)
    eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) Store Probe Lookup Run) as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold succAfter; change (LevelConstructed (appendLevelGraph graph true (NodeSucc key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeSucc key))
      (decode (makeHandle (constructorSchema CSucc) (W 1) (count (constructorSchema CSucc) (heap state) (W 1)))))).
    apply constructed_append; assumption.
  - unfold succAfter; rewrite <- with_succ_graph_scratch.
    eapply succ_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
Qed.
Print Assumptions succ_call_constructs_persistent.
Print Assumptions succ_call_constructs_scratch.
End AguaLArenaSuccCallConstruction.
