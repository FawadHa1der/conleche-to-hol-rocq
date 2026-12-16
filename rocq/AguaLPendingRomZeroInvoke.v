(** Actual zero intern protocol, including scratch hits and insertions.
    The physical metadata lemma proves the graph invariant directly after
    an append. Existing child denotations suffice, without requiring that
    the initial state has an empty scratch history. The result retains
    all five stores, all earlier views and the returned tree. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words
  AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaAppend AguaLArenaColumnOtherObservations AguaLArenaHandleTagTable
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical
  AguaLArenaNullaryCallFootprint AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphClosed AguaLArenaZeroLevelObservation AguaLArenaLevelDenotation
  AguaLArenaLevelFreshRows AguaLArenaLevelFreshView AguaLArenaZeroCallConstruction AguaLArenaGrowHash
  AguaLArenaLevelGraphExtension AguaLArenaLevelStores AguaLArenaZeroLevelStores
  AguaLArenaProtectedObservations AguaLArenaZeroPushCallNames
  AguaLArenaNullaryInternCode AguaLArenaTable AguaLArenaProbe AguaLArenaFindCode AguaLArenaFindReady
  AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel
  AguaLArenaZeroProbeDenotation AguaLStage.
Import ListNotations AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words AguaL
  AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation
  AguaLArenaStoreProbe AguaLArenaAppend AguaLArenaColumnOtherObservations AguaLArenaHandleTagTable
  AguaLArenaNullaryFind AguaLArenaNullaryAppend AguaLArenaNullaryPushCode AguaLArenaNullaryPushLogical
  AguaLArenaNullaryCallFootprint AguaLArenaLevelGraph AguaLArenaLevelPhysical AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphClosed AguaLArenaZeroLevelObservation AguaLArenaLevelDenotation
  AguaLArenaLevelFreshRows AguaLArenaLevelFreshView AguaLArenaZeroCallConstruction AguaLArenaGrowHash
  AguaLArenaLevelGraphExtension AguaLArenaLevelStores AguaLArenaZeroLevelStores
  AguaLArenaProtectedObservations AguaLArenaZeroPushCallNames
  AguaLArenaNullaryInternCode AguaLArenaTable AguaLArenaProbe AguaLArenaFindCode AguaLArenaFindReady
  AguaLArenaNullaryInternControl AguaLArenaNullaryInternFind AguaLArenaNullaryInternModel
  AguaLArenaZeroProbeDenotation AguaLStage.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomZeroInvoke.
Local Opaque U W.

(** Adapted from AguaLArenaZeroCallConstruction. *)
Theorem zero_graph_call_persistent graph p name fuel growth state j d values final :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) false
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  count (constructorSchema CZero) (heap state) (W 0)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  LevelGraphInvariant (zeroAfter graph false) /\ LevelObserved (zeroAfter graph false) (heap final) /\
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
  - unfold zeroAfter; change (LevelGraphInvariant (appendLevelGraph graph false NodeZero
      (physicalNodeMetadata arenaTagTable (heap state) NodeZero)
      (decode (makeHandle (constructorSchema CZero) (W 0) (W 0))))).
    apply (physical_append_level_invariant graph (heap state)); [exact Built|exact Obs|exact I].
  - split.
    + unfold zeroAfter; rewrite <- with_zero_graph_persistent.
      eapply zero_frame_level_observed with (m:=heap state) (t:=W 0) (vs:=[W 0]) (j:=j) (i:=W 0) (q:=W 0) (on:=false); [|reflexivity|exact Obs|exact Post].
      rewrite Memory; intros a Col Slot; reflexivity.
    + exact Post.
Qed.

Theorem zero_graph_call_scratch graph p name fuel growth state j d values final on :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  count (constructorSchema CZero) (heap state) (W 1)=W 0 /\ values=[W 0] /\ locals final=locals state /\
  LevelGraphInvariant (zeroAfter graph true) /\ LevelObserved (zeroAfter graph true) (heap final) /\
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
  - unfold zeroAfter; change (LevelGraphInvariant (appendLevelGraph graph true NodeZero
      (physicalNodeMetadata arenaTagTable (heap state) NodeZero)
      (decode (makeHandle (constructorSchema CZero) (W 1) (W 0))))).
    apply (physical_append_level_invariant graph (heap state)); [exact Built|exact Obs|exact I].
  - split.
    + unfold zeroAfter; rewrite <- with_zero_graph_scratch.
      eapply zero_frame_level_observed with (m:=heap state) (t:=W 1) (vs:=[W 0]) (j:=j) (i:=W 0) (q:=W 0) (on:=on); [|reflexivity|exact Obs|exact Post].
      rewrite Memory; intros a Col Slot; reflexivity.
    + exact Post.
Qed.

(** Adapted from AguaLArenaZeroFreshDenotation. *)
Theorem zero_graph_denotes N names graph m scratch :
  LevelGraphInvariant graph -> LevelObserved graph m ->
  count (constructorSchema CZero) m (levelTierWord scratch)=W 0 ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (zeroAfter graph scratch)
    (makeHandle (constructorSchema CZero) (levelTierWord scratch) (W 0)) TreeZero.
Proof.
  intros Built Obs Empty Open.
  destruct Built as [Size Rest].
  assert (Count:U (W 0)=Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) NodeZero)).
  { rewrite <-Empty; destruct Obs as [_ [P S]]; destruct scratch;
      [exact (zero_count _ _ _ S)|exact (zero_count _ _ _ P)]. }
  apply denotes_zero with (d:=W 0).
  exact (append_level_fresh graph scratch NodeZero (W 0)
    (decode (makeHandle (constructorSchema CZero) (levelTierWord scratch) (W 0))) (W 0)
    Size Count ltac:(reflexivity) Open).
Qed.

(** Adapted from AguaLArenaZeroFullPost. *)
Definition ZeroFullPost N names before value m := exists graph,
  LevelViewsExtend before graph /\ LevelGraphInvariant graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (TreeZero).
Theorem zero_full_post_hit N names graph value m :
  LevelGraphInvariant graph -> LevelStores graph m ->
  LevelDenotes N names graph value (TreeZero) -> ZeroFullPost N names graph value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V; exact V|];
    exact (conj Built (conj Stores Value)).
Qed.
Theorem zero_full_post_append N names graph value m mf scratch :
  LevelGraphInvariant graph -> ConstructorFrame CZero m mf -> LevelStores graph m ->
  LevelGraphInvariant (zeroAfter graph scratch) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) mf (levelScratchOpen graph)
    (zeroRows (persistentLevels (zeroAfter graph scratch)))
    (zeroRows (scratchLevels (zeroAfter graph scratch))) ->
  LevelDenotes N names (zeroAfter graph scratch) value (TreeZero) ->
  ZeroFullPost N names graph value mf.
Proof.
  intros Before Frame Stores Built Own Value; exists (zeroAfter graph scratch); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 Before).
  - split; [exact Built|]; split; [|exact Value].
    eapply zero_after_level_stores; eassumption.
Qed.

(** Adapted from AguaLArenaZeroCallFull. *)
Theorem zero_call_full_persistent N names graph p name fuel growth state j d values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) false
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 0;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 0) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup Run.
  destruct (zero_graph_call_persistent graph p name fuel growth state j d values final Built Obs Store Probe Lookup Run)
    as [Empty [Values [Locals [Appended [Observed Post]]]]].
  split; [exact Values|]; split; [exact Locals|].
  pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Frame:ConstructorFrame CZero (heap state) (heap final)).
  { exact (zero_call_protected p name fuel growth state (W 0) j d values final _ eq_refl Persistent Layout0 Probe Lookup Run). }
  assert (Mode:levelScratchOpen graph=false).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply zero_full_post_append; [exact Built|exact Frame|exact Stores|exact Appended| |].
  - rewrite Mode; exact Post.
  -
  exact (zero_graph_denotes N names graph (heap state) false Built Obs Empty
    ltac:(discriminate)).
Qed.

Theorem zero_call_full_scratch N names graph p name fuel growth state j d values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap state) true
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap state) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;j;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  invoke p (exec p fuel) name [W 1;j] state=Ok (values,final) ->
  values=[W 0] /\ locals final=locals state /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 1) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (zero_graph_call_scratch graph p name fuel growth state j d values final true Built Obs Store Probe Lookup Run)
    as [Empty [Values [Locals [Appended [Observed Post]]]]].
  split; [exact Values|]; split; [exact Locals|].
  pose proof Store as [_ [_ [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Frame:ConstructorFrame CZero (heap state) (heap final)).
  { exact (zero_call_protected p name fuel growth state (W 1) j d values final _ eq_refl Scratch Layout1 Probe Lookup Run). }
  assert (Mode:levelScratchOpen graph=true).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply zero_full_post_append; [exact Built|exact Frame|exact Stores|exact Appended| |].
  - rewrite Mode; exact Post.
  -
  exact (zero_graph_denotes N names graph (heap state) true Built Obs Empty
    (fun _=>Open)).
Qed.

(** Adapted from AguaLArenaZeroPushFull. *)
Theorem zero_push_full_persistent N names graph p fuel name growth s d r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) false
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap s) (W 0) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 0)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 0) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 0;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (zero_call_full_persistent N names graph p name fuel growth s (locals s 4) d values mid
    Stores Built Obs Store Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.

Theorem zero_push_full_scratch N names graph p fuel name growth s d r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) true
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  storeProbe (constructorSchema CZero) (heap s) (W 1) (fun _=>true) true (W 0) nullaryHash=[W 0;W 0;locals s 4;d] ->
  lookup p name=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryPushCall name (W 1)) s=Ok (r,final) ->
  r=Normal /\ locals final 3=W 0 /\
    ZeroFullPost N names graph (makeHandle (constructorSchema CZero) (W 1) (W 0)) (heap final).
Proof.
  intros Stores Built Obs Store Probe Lookup; cbn [nullaryPushCall step evalArgs evalE bind].
  destruct (invoke p (exec p fuel) name [W 1;locals s 4] s) as [[values mid]|err] eqn:Call;
    cbn [bind]; [|discriminate].
  destruct (zero_call_full_scratch N names graph p name fuel growth s (locals s 4) d values mid
    Stores Built Obs Store Probe Lookup Call) as [Values [Locals Post]].
  subst values; intro Run; injection Run as Signal Output; subst r final.
  split; [reflexivity|split; [reflexivity|exact Post]].
Qed.

(** Adapted from AguaLArenaZeroScratchFull. *)
Local Opaque U W probe.
Theorem zero_scratch_full N names graph p fuel findName pushName growth s r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) -> locals s 0=nullaryHash ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) true
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryScratch findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ZeroFullPost N names graph value (heap final).
Proof.
  intros Stores Built Obs Hash Store FindLookup PushLookup Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold nullaryScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word LevelKind (constructorSchema CZero) tt p fuel findName (W 1) s
    (zeroRows (scratchLevels graph)) signal mid ltac:(intro a; destruct a; reflexivity)
    Hash FindLookup Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 2147483648) i); split; [reflexivity|].
    change (ZeroFullPost N names graph (add (W 2147483648) i) (heap s)).
    rewrite <-(nullary_handle_one (constructorSchema CZero) i ltac:(split; reflexivity)).
    eapply zero_full_post_hit; [exact Built|exact Stores|].
    exact (zero_probe_denotes N names graph (heap s) (W 1) i j d eq_refl Scratch Layout1 (eq_sym Probe) Found Open).
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (nullaryPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Push;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:storeProbe (constructorSchema CZero) (heap ready) (W 1) (fun _=>true) true (W 0) nullaryHash=
      [W 0;W 0;locals ready 4;d]).
    { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
    destruct (zero_push_full_scratch N names graph p fuel pushName growth ready d signal after
      Stores Built Obs Store MissProbe PushLookup Push) as [Signal [Index Post]].
    subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
    injection Run as Signal Output; subst r final.
    exists (W 2147483648); split; [reflexivity|exact Post].
Qed.

(** Adapted from AguaLArenaZeroInternFull. *)
Local Opaque U W probe.
Theorem zero_intern_full N names graph p fuel findName pushName growth s on r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  step p (exec p fuel) (nullaryInternBody findName pushName) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ZeroFullPost N names graph value (heap final).
Proof.
  intros Stores Built Obs Store FindLookup PushLookup Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold nullaryInternBody in Run; cbn [step evalE bind] in Run.
  set (start:=setLoc s 0 nullaryHash) in *.
  destruct (step p (exec p fuel) (nullaryFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (nullary_find_call unit word LevelKind (constructorSchema CZero) tt p fuel findName (W 0) start
    (zeroRows (persistentLevels graph)) signal mid ltac:(intro a; destruct a; reflexivity)
    eq_refl FindLookup Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]];
    rewrite Values in Run,Probe.
  - rewrite nullary_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add (W 0) i); split; [reflexivity|].
    change (ZeroFullPost N names graph (add (W 0) i) (heap s)).
    rewrite <-(nullary_handle_zero (constructorSchema CZero) i ltac:(split; reflexivity)).
    eapply zero_full_post_hit; [exact Built|exact Stores|].
    exact (zero_probe_denotes N names graph (heap s) (W 0) i j d eq_refl Persistent Layout0 (eq_sym Probe) Found eq_refl).
  - rewrite nullary_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [2%nat;3%nat;4%nat;5%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC nullaryOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply nullary_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (nullaryScratch findName pushName) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (zero_scratch_full N names graph p fuel findName pushName growth ready signal after
        Stores Built Obs eq_refl Store FindLookup PushLookup Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (nullaryPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Push;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:storeProbe (constructorSchema CZero) (heap ready) (W 0) (fun _=>true) true (W 0) nullaryHash=
        [W 0;W 0;locals ready 4;d]).
      { unfold storeProbe; unfold nullaryProbe in Probe; symmetry; exact Probe. }
      destruct (zero_push_full_persistent N names graph p fuel pushName growth ready d signal after
        Stores Built Obs Store MissProbe PushLookup Push) as [Signal [Index Post]].
      subst signal; rewrite nullary_return in Run; rewrite Index,add_zero in Run.
      injection Run as Signal Output; subst r final.
      exists (W 0); split; [reflexivity|exact Post].
Qed.

(** Adapted from AguaLArenaZeroInvokeFull. *)
Theorem zero_invoke_full N names graph p fuel name findName pushName growth s on values final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  NullaryStore unit word LevelKind (constructorSchema CZero) (heap s) on
    (zeroRows (persistentLevels graph)) (zeroRows (scratchLevels graph)) ->
  lookup p findName=Some (exactNullaryFind 9) ->
  lookup p pushName=Some (exactNullaryPush 8 9 (W 8) growth) ->
  lookup p name=Some (exactNullaryIntern findName pushName) ->
  invoke p (exec p fuel) name [] s=Ok (values,final) ->
  locals final=locals s /\ exists value,values=[value] /\ ZeroFullPost N names graph value (heap final).
Proof.
  intros Stores Built Obs Store FindLookup PushLookup Lookup Run; apply invoke_body with
    (fd:=exactNullaryIntern findName pushName) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (nullaryInternBody findName pushName)
    (State (heap s) (localsInit []))=Ok (r,last)) in Body.
  destruct (zero_intern_full N names graph p fuel findName pushName growth
    (State (heap s) (localsInit [])) on r last
    Stores Built Obs Store FindLookup PushLookup Body) as [value [Signal Result]].
  subst r final; cbn [retVal] in Values; split; [reflexivity|exists value; split; assumption].
Qed.

End AguaLPendingRomZeroInvoke.
Print Assumptions AguaLPendingRomZeroInvoke.zero_invoke_full.
