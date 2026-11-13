(** Complete actual max/imax allocation extends the constructed graph and
    full physical interpretation. Input packing bounds follow existing views. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction AguaLArenaLevelFreshView
  AguaLArenaLevelDenotationBounds AguaLArenaBinaryLevelObservation.
Import ListNotations X64Words AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaRelation AguaLArenaKeyedProbe AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable
  AguaLArenaColumnPackedRelation AguaLArenaPairColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelConstruction AguaLArenaLevelFreshView
  AguaLArenaLevelDenotationBounds AguaLArenaBinaryLevelObservation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaBinaryCallConstruction.
Definition binaryAfter graph m imax scratch a b :=
  let tier:=levelTierWord scratch in let schema:=constructorSchema (binaryConstructor imax) in
  appendLevelGraph graph scratch (binaryNode imax a b) (pairHasParam arenaTagTable m a b)
    (decode (makeHandle schema tier (count schema m tier))).
Lemma binary_physical_metadata table m imax a b :
  physicalNodeMetadata table m (binaryNode imax a b)=pairHasParam table m a b.
Proof. destruct imax; reflexivity. Qed.
Local Opaque U W.
Theorem binary_call_constructs_persistent graph imax p name fuel state a b j d values final :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelPresent graph a -> LevelPresent graph b ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) false (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;a;b;j] state=Ok (values,final) ->
  values=[count (constructorSchema (binaryConstructor imax)) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema (binaryConstructor imax)) (heap state) (W 0))<nodeCapacity (constructorSchema (binaryConstructor imax)) /\
  LevelConstructed (binaryAfter graph (heap state) imax false a b) /\
  LevelObserved (binaryAfter graph (heap state) imax false a b) (heap final) /\
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap final) false (binaryRows (persistentLevels (binaryAfter graph (heap state) imax false a b)) imax)
      (binaryRows (scratchLevels (binaryAfter graph (heap state) imax false a b)) imax).
Proof.
  intros Built Obs ChildA ChildB Store Probe Lookup Run.
  pose proof (proj1 Store) as [_ [_ [_ [_ [Layout _]]]]].
  destruct (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state (W 0) a b j d values final (constructor_schema_wf (binaryConstructor imax))
    ltac:(destruct imax; reflexivity) ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate)
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (pair_column_push_persistent p name fuel LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state a b j d values final (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax)
    (constructor_schema_wf (binaryConstructor imax)) ltac:(destruct imax; reflexivity)
    (level_present_bound graph a ChildA) (level_present_bound graph b ChildB)
    ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate)
    Store Probe Lookup Run) as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold binaryAfter; rewrite <-(binary_physical_metadata arenaTagTable (heap state) imax a b).
    apply constructed_append; [exact Built|exact Obs|destruct imax; exact (conj ChildA ChildB)].
  - split.
    + unfold binaryAfter; rewrite <-with_binary_graph_persistent.
      eapply binary_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
    + destruct imax; exact Post.
Qed.
Print Assumptions binary_call_constructs_persistent.
Theorem binary_call_constructs_scratch graph imax p name fuel state a b j d values final on :
  LevelConstructed graph -> LevelObserved graph (heap state) -> LevelPresent graph a -> LevelPresent graph b ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;a;b;j] state=Ok (values,final) ->
  values=[count (constructorSchema (binaryConstructor imax)) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema (binaryConstructor imax)) (heap state) (W 1))<nodeCapacity (constructorSchema (binaryConstructor imax)) /\
  LevelConstructed (binaryAfter graph (heap state) imax true a b) /\
  LevelObserved (binaryAfter graph (heap state) imax true a b) (heap final) /\
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap final) on (binaryRows (persistentLevels (binaryAfter graph (heap state) imax true a b)) imax)
      (binaryRows (scratchLevels (binaryAfter graph (heap state) imax true a b)) imax).
Proof.
  intros Built Obs ChildA ChildB Store Probe Lookup Run.
  pose proof (proj1 Store) as [_ [_ [_ [_ [_ Layout]]]]].
  destruct (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state (W 1) a b j d values final (constructor_schema_wf (binaryConstructor imax))
    ltac:(destruct imax; reflexivity) ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate)
    eq_refl Layout Probe Lookup Run) as [Bound Frame].
  destruct (pair_column_push_scratch p name fuel LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state a b j d values final on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax)
    (constructor_schema_wf (binaryConstructor imax)) ltac:(destruct imax; reflexivity)
    (level_present_bound graph a ChildA) (level_present_bound graph b ChildB)
    ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate) ltac:(destruct imax; discriminate)
    Store Probe Lookup Run) as [Values [Locals Post]].
  split; [exact Values|]; split; [exact Locals|]; split; [exact Bound|]; split.
  - unfold binaryAfter; rewrite <-(binary_physical_metadata arenaTagTable (heap state) imax a b).
    apply constructed_append; [exact Built|exact Obs|destruct imax; exact (conj ChildA ChildB)].
  - split.
    + unfold binaryAfter; rewrite <-with_binary_graph_scratch.
      eapply binary_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
    + destruct imax; exact Post.
Qed.
Print Assumptions binary_call_constructs_scratch.
End AguaLArenaBinaryCallConstruction.
