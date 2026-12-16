(** Actual succ intern protocol, including scratch hits and insertions.
    The physical metadata lemma proves the graph invariant directly after
    an append. Existing child denotations suffice, without requiring that
    the initial state has an empty scratch history. The result retains
    all five stores, all earlier views and the returned tree. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words
  AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical
  AguaLArenaSuccLevelObservation AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationExtension AguaLArenaLevelFreshRows AguaLArenaLevelFreshView
  AguaLArenaSuccCallConstruction AguaLArenaWordAppend AguaLArenaLevelStores AguaLArenaSuccLevelStores
  AguaLArenaProtectedObservations AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataSemantics
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaTable
  AguaLArenaWordFind AguaLArenaFindRenaming AguaLArenaWordInternControl AguaLArenaWordInternFind
  AguaLArenaSuccProbeDenotation X64CompilerBin AguaLStage.
Import ListNotations AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words AguaL
  AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnWordRelation AguaLArenaLevelColumnCode
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical
  AguaLArenaSuccLevelObservation AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation
  AguaLArenaLevelDenotationExtension AguaLArenaLevelFreshRows AguaLArenaLevelFreshView
  AguaLArenaSuccCallConstruction AguaLArenaWordAppend AguaLArenaLevelStores AguaLArenaSuccLevelStores
  AguaLArenaProtectedObservations AguaLArenaLevelDenotationProof AguaLArenaLevelMetadataSemantics
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaTable
  AguaLArenaWordFind AguaLArenaFindRenaming AguaLArenaWordInternControl AguaLArenaWordInternFind
  AguaLArenaSuccProbeDenotation X64CompilerBin AguaLStage.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomSuccInvoke.
Local Opaque U W.

(** Adapted from AguaLArenaSuccCallConstruction. *)
Theorem succ_graph_call_persistent graph p name fuel state key j d values final :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelPresent graph key ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) false
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CSucc) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema CSucc) (heap state) (W 0))<nodeCapacity (constructorSchema CSucc) /\
  LevelGraphInvariant (succAfter graph (heap state) false key) /\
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
  - unfold succAfter; change (LevelGraphInvariant (appendLevelGraph graph false (NodeSucc key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeSucc key))
      (decode (makeHandle (constructorSchema CSucc) (W 0) (count (constructorSchema CSucc) (heap state) (W 0)))))).
    apply (physical_append_level_invariant graph (heap state)); assumption.
  - unfold succAfter; rewrite <- with_succ_graph_persistent.
    eapply succ_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
Qed.
Theorem succ_graph_call_scratch graph p name fuel state key j d values final on :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelPresent graph key ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CSucc) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema CSucc) (heap state) (W 1))<nodeCapacity (constructorSchema CSucc) /\
  LevelGraphInvariant (succAfter graph (heap state) true key) /\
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
  - unfold succAfter; change (LevelGraphInvariant (appendLevelGraph graph true (NodeSucc key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeSucc key))
      (decode (makeHandle (constructorSchema CSucc) (W 1) (count (constructorSchema CSucc) (heap state) (W 1)))))).
    apply (physical_append_level_invariant graph (heap state)); assumption.
  - unfold succAfter; rewrite <- with_succ_graph_scratch.
    eapply succ_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
Qed.

(** Adapted from AguaLArenaSuccFreshDenotation. *)
Theorem succ_graph_denotes N names graph m scratch key child :
  LevelGraphInvariant graph -> LevelObserved graph m -> LevelDenotes N names graph key child ->
  U (count (constructorSchema CSucc) m (levelTierWord scratch))<nodeCapacity (constructorSchema CSucc) ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (succAfter graph m scratch key)
    (makeHandle (constructorSchema CSucc) (levelTierWord scratch)
      (count (constructorSchema CSucc) m (levelTierWord scratch))) (TreeSucc child).
Proof.
  intros Built Obs Child Bound Open.
  destruct Built as [Size Rest].
  assert (Count:U (count (constructorSchema CSucc) m (levelTierWord scratch))=
    Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) (NodeSucc key))).
  { destruct Obs as [_ [P S]]; destruct scratch; [exact (succ_count _ _ _ S)|exact (succ_count _ _ _ P)]. }
  unfold succAfter.
  eapply denotes_succ with (u:=key) (d:=levelHasParam arenaTagTable m key).
  - exact (append_level_fresh graph scratch (NodeSucc key) (levelHasParam arenaTagTable m key)
      (decode (makeHandle (constructorSchema CSucc) (levelTierWord scratch)
        (count (constructorSchema CSucc) m (levelTierWord scratch))))
      (count (constructorSchema CSucc) m (levelTierWord scratch)) Size Count Bound Open).
  - eapply level_denotes_extend; [intros h a Same; exact Same| |exact Child].
    apply level_graph_views_extend; apply append_level_graph_extend; exact Size.
Qed.

(** Adapted from AguaLArenaSuccFullPost. *)
Definition SuccFullPost N names before child value m := exists graph,
  LevelViewsExtend before graph /\ LevelGraphInvariant graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (TreeSucc child).
Theorem succ_full_post_hit N names graph child value m :
  LevelGraphInvariant graph -> LevelStores graph m ->
  LevelDenotes N names graph value (TreeSucc child) -> SuccFullPost N names graph child value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V; exact V|];
    exact (conj Built (conj Stores Value)).
Qed.
Theorem succ_full_post_append N names graph child value m mf scratch key :
  LevelGraphInvariant graph -> LevelGraphInvariant (succAfter graph m scratch key) ->
  LevelStores (succAfter graph m scratch key) mf ->
  LevelDenotes N names (succAfter graph m scratch key) value (TreeSucc child) ->
  SuccFullPost N names graph child value mf.
Proof.
  intros Before Built Stores Value; exists (succAfter graph m scratch key); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 Before).
  - exact (conj Built (conj Stores Value)).
Qed.

(** Adapted from AguaLArenaSuccCallDenotation. *)
Theorem succ_call_denotes_persistent N names graph p name fuel state key child j d values final :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) false
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  exists i, values=[i] /\ locals final=locals state /\
    LevelGraphInvariant (succAfter graph (heap state) false key) /\
    LevelObserved (succAfter graph (heap state) false key) (heap final) /\
    LevelDenotes N names (succAfter graph (heap state) false key)
      (makeHandle (constructorSchema CSucc) (W 0) i) (TreeSucc child).
Proof.
  intros Built Obs Child Store Probe Lookup Run.
  destruct (succ_graph_call_persistent graph p name fuel state key j d values final Built Obs
    (level_denotes_view N names graph key child Child) Store Probe Lookup Run)
    as [Values [Locals [Bound [Appended Observed]]]].
  exists (count (constructorSchema CSucc) (heap state) (W 0)); split; [exact Values|];
    split; [exact Locals|]; split; [exact Appended|]; split; [exact Observed|].
  exact (succ_graph_denotes N names graph (heap state) false key child Built Obs Child Bound ltac:(discriminate)).
Qed.
Theorem succ_call_denotes_scratch N names graph p name fuel state key child j d values final :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) true
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  keyedProbe 7 (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  exists i, values=[i] /\ locals final=locals state /\
    LevelGraphInvariant (succAfter graph (heap state) true key) /\
    LevelObserved (succAfter graph (heap state) true key) (heap final) /\
    LevelDenotes N names (succAfter graph (heap state) true key)
      (makeHandle (constructorSchema CSucc) (W 1) i) (TreeSucc child).
Proof.
  intros Built Obs Child Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof (proj1 Store) as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (succ_graph_call_scratch graph p name fuel state key j d values final true Built Obs
    (level_denotes_view N names graph key child Child) Store Probe Lookup Run)
    as [Values [Locals [Bound [Appended Observed]]]].
  exists (count (constructorSchema CSucc) (heap state) (W 1)); split; [exact Values|];
    split; [exact Locals|]; split; [exact Appended|]; split; [exact Observed|].
  exact (succ_graph_denotes N names graph (heap state) true key child Built Obs Child Bound (fun _=>Open)).
Qed.

(** Adapted from AguaLArenaSuccPushFull. *)
Theorem succ_push_full N names graph p name fuel state child j d r final scratch base :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph (locals state 0) child ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) scratch
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  locals state 5=j -> base=makeHandle (constructorSchema CSucc) (levelTierWord scratch) (W 0) ->
  keyedProbe 7 (heap state) (levelTierWord scratch) (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ SuccFullPost N names graph child (add base (locals final 4)) (heap final).
Proof.
  intros Stores Built Obs Child Store J Base Probe Lookup; cbn [wordPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (succ_call_denotes_scratch N names graph p name fuel state (locals state 0) child j d values mid
      Built Obs Child Store Probe Lookup Call) as [i [Values [Locals [Appended [Observed Value]]]]].
    pose proof (level_column_push_scratch p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state
      (locals state 0) j d values mid true (succRows (persistentLevels graph)) (succRows (scratchLevels graph))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store Probe Lookup Call) as [_ [_ PostStore]].
    pose proof (level_column_call_frame p name fuel (constructorSchema CSucc) 55 arenaTagTable state (W 1)
      (locals state 0) j d values mid (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) eq_refl (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Call) as [_ Frame].
    assert (Mode:levelScratchOpen graph=true).
    { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
    assert (All:LevelStores (succAfter graph (heap state) true (locals state 0)) (heap mid)).
    { eapply (succ_after_level_stores graph (heap state) (heap mid) true (W 1) (locals state 0) j);
        [reflexivity|exact Stores|exact Frame|].
      rewrite Mode; exact PostStore. }

    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (SuccFullPost N names graph child (add base i) (heap mid)).
    rewrite Base,<-handle_from_base.
    exact (succ_full_post_append N names graph child _ (heap state) (heap mid) true (locals state 0)
      Built Appended All Value).
  - destruct (succ_call_denotes_persistent N names graph p name fuel state (locals state 0) child j d values mid
      Built Obs Child Store Probe Lookup Call) as [i [Values [Locals [Appended [Observed Value]]]]].
    pose proof (level_column_push_persistent p name fuel LevelKind (constructorSchema CSucc) 55 arenaTagTable state
      (locals state 0) j d values mid (succRows (persistentLevels graph)) (succRows (scratchLevels graph))
      (constructor_schema_wf CSucc) eq_refl ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)
      Store Probe Lookup Call) as [_ [_ PostStore]].
    pose proof (level_column_call_frame p name fuel (constructorSchema CSucc) 55 arenaTagTable state (W 0)
      (locals state 0) j d values mid (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
      ltac:(discriminate) ltac:(discriminate) eq_refl (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Call) as [_ Frame].
    assert (Mode:levelScratchOpen graph=false).
    { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
    assert (All:LevelStores (succAfter graph (heap state) false (locals state 0)) (heap mid)).
    { eapply (succ_after_level_stores graph (heap state) (heap mid) false (W 0) (locals state 0) j);
        [reflexivity|exact Stores|exact Frame|].
      rewrite Mode; exact PostStore. }

    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (SuccFullPost N names graph child (add base i) (heap mid)).
    rewrite Base,<-handle_from_base.
    exact (succ_full_post_append N names graph child _ (heap state) (heap mid) false (locals state 0)
      Built Appended All Value).
Qed.

(** Adapted from AguaLArenaSuccScratchFull. *)
Local Opaque U W keyedProbe.
Theorem succ_scratch_full N names graph p fuel findName pushName sb s child r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) -> LevelDenotes N names graph (locals s 0) child ->
  locals s 1=fnvWord (locals s 0) -> sb=makeHandle (constructorSchema CSucc) (W 1) (W 0) ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap s) true
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ SuccFullPost N names graph child value (heap final).
Proof.
  intros Stores Built Obs Child Hash Base Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CSucc) p fuel findName (W 1) s
    (succRows (scratchLevels graph)) signal mid Hash Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (SuccFullPost N names graph child (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply succ_full_post_hit; [exact Built|exact Stores|].
    exact (succ_probe_denotes N names graph (heap s) (W 1) i (locals s 0) child j d eq_refl
      Scratch Layout1 (eq_sym Probe) Found Open Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 7 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (succ_push_full N names graph p pushName fuel ready child (locals ready 5) d signal after true sb
      Stores Built Obs Child Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Post).
Qed.

(** Adapted from AguaLArenaSuccInternFull. *)
Local Opaque U W keyedProbe.
Theorem succ_intern_full N names graph p fuel findName pushName pb sb s child on r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) -> LevelDenotes N names graph (locals s 0) child ->
  WordBases (constructorSchema CSucc) pb sb ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap s) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ SuccFullPost N names graph child value (heap final).
Proof.
  intros Stores Built Obs Child [PB SB] Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CSucc) p fuel findName (W 0) start
    (succRows (persistentLevels graph)) signal mid eq_refl Find Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    change (SuccFullPost N names graph child (add pb i) (heap s)).
    rewrite PB,<-handle_from_base; eapply succ_full_post_hit; [exact Built|exact Stores|].
    exact (succ_probe_denotes N names graph (heap s) (W 0) i (locals s 0) child j d eq_refl
      Persistent Layout0 (eq_sym Probe) Found eq_refl Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (succ_scratch_full N names graph p fuel findName pushName sb ready child signal after
        Stores Built Obs Child eq_refl SB Store Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 7 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (succ_push_full N names graph p pushName fuel ready child (locals ready 5) d signal after false pb
        Stores Built Obs Child Store eq_refl PB MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); exact (conj eq_refl Post).
Qed.

(** Adapted from AguaLArenaSuccInvokeFull. *)
Theorem succ_invoke_full N names graph p fuel name findName pushName pb sb state key child on values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelDenotes N names graph key child ->
  WordBases (constructorSchema CSucc) pb sb ->
  WordColumnStore word LevelKind (constructorSchema CSucc) 55 (W 0) (fun x=>x) fnvWord (heap state) on
    (succRows (persistentLevels graph)) (succRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 7 1) ->
  lookup p pushName=Some (completeLevelColumnPush (constructorSchema CSucc) 55 arenaTagTable) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ SuccFullPost N names graph child value (heap final).
Proof.
  intros Stores Built Obs Child Bases Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (succ_intern_full N names graph p fuel findName pushName pb sb
    (State (heap state) (localsInit [key])) child on r last Stores Built Obs Child Bases Store Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.

End AguaLPendingRomSuccInvoke.
Print Assumptions AguaLPendingRomSuccInvoke.succ_invoke_full.
