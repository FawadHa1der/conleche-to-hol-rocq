(** Actual param intern protocol, including scratch hits and insertions.
    The physical metadata lemma proves the graph invariant directly after
    an append. Existing child denotations suffice, without requiring that
    the initial state has an empty scratch history. The result retains
    all five stores, all earlier views and the returned tree. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words
  AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordCallFrame AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed
  AguaLArenaLevelPhysical AguaLArenaParamLevelObservation AguaLArenaLevelColumnCode
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelFreshRows AguaLArenaLevelFreshView AguaLArenaParamCallConstruction
  AguaLArenaLevelStores AguaLArenaParamLevelStores AguaLArenaProtectedObservations
  AguaLArenaLevelMetadataSemantics AguaLArenaWordCallProtected
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaTable AguaLArenaWordFind
  AguaLArenaFindRenaming AguaLArenaWordInternControl AguaLArenaWordInternFind
  AguaLArenaParamProbeDenotation X64CompilerBin AguaLStage.
Import ListNotations AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words AguaL
  AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe
  AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaWordAppend AguaLArenaWordPushInvoke
  AguaLArenaWordCallFrame AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed
  AguaLArenaLevelPhysical AguaLArenaParamLevelObservation AguaLArenaLevelColumnCode
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelFreshRows AguaLArenaLevelFreshView AguaLArenaParamCallConstruction
  AguaLArenaLevelStores AguaLArenaParamLevelStores AguaLArenaProtectedObservations
  AguaLArenaLevelMetadataSemantics AguaLArenaWordCallProtected
  AguaLArenaWordInternCode AguaLArenaWordInternModel AguaLArenaTable AguaLArenaWordFind
  AguaLArenaFindRenaming AguaLArenaWordInternControl AguaLArenaWordInternFind
  AguaLArenaParamProbeDenotation X64CompilerBin AguaLStage.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomParamInvoke.
Local Opaque U W.

(** Adapted from AguaLArenaParamCallConstruction. *)
Theorem param_graph_call_persistent graph p name fuel state key j d values final :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) false
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe 15 (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CParam) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema CParam) (heap state) (W 0))<nodeCapacity (constructorSchema CParam) /\
  LevelGraphInvariant (paramAfter graph (heap state) false key) /\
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
  - unfold paramAfter; change (LevelGraphInvariant (appendLevelGraph graph false (NodeParam key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeParam key))
      (decode (makeHandle (constructorSchema CParam) (W 0) (count (constructorSchema CParam) (heap state) (W 0)))))).
    apply (physical_append_level_invariant graph (heap state)); [exact Built|exact Obs|exact I].
  - split.
    + unfold paramAfter; rewrite <- with_param_graph_persistent.
      eapply param_frame_level_observed with (m:=heap state) (t:=W 0) (vs:=[key]) (j:=j)
        (i:=count (constructorSchema CParam) (heap state) (W 0)) (q:=key) (on:=false);
        [intros a Col Slot; exact (Frame a Slot)|reflexivity|exact Obs|exact Post].
    + exact Post.
Qed.

Theorem param_graph_call_scratch graph p name fuel state key j d values final on :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe 15 (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  values=[count (constructorSchema CParam) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema CParam) (heap state) (W 1))<nodeCapacity (constructorSchema CParam) /\
  LevelGraphInvariant (paramAfter graph (heap state) true key) /\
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
  - unfold paramAfter; change (LevelGraphInvariant (appendLevelGraph graph true (NodeParam key)
      (physicalNodeMetadata arenaTagTable (heap state) (NodeParam key))
      (decode (makeHandle (constructorSchema CParam) (W 1) (count (constructorSchema CParam) (heap state) (W 1)))))).
    apply (physical_append_level_invariant graph (heap state)); [exact Built|exact Obs|exact I].
  - split.
    + unfold paramAfter; rewrite <- with_param_graph_scratch.
      eapply param_frame_level_observed with (m:=heap state) (t:=W 1) (vs:=[key]) (j:=j)
        (i:=count (constructorSchema CParam) (heap state) (W 1)) (q:=key) (on:=on);
        [intros a Col Slot; exact (Frame a Slot)|reflexivity|exact Obs|exact Post].
    + exact Post.
Qed.

(** Adapted from AguaLArenaParamFreshDenotation. *)
Theorem param_graph_denotes N names graph m scratch key name :
  LevelGraphInvariant graph -> LevelObserved graph m -> names key=Some name ->
  U (count (constructorSchema CParam) m (levelTierWord scratch))<nodeCapacity (constructorSchema CParam) ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (paramAfter graph m scratch key)
    (makeHandle (constructorSchema CParam) (levelTierWord scratch)
      (count (constructorSchema CParam) m (levelTierWord scratch))) (TreeParam name).
Proof.
  intros Built Obs Name Bound Open.
  destruct Built as [Size Rest].
  assert (Count:U (count (constructorSchema CParam) m (levelTierWord scratch))=
    Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) (NodeParam key))).
  { destruct Obs as [_ [P S]]; destruct scratch; [exact (param_count _ _ _ S)|exact (param_count _ _ _ P)]. }
  unfold paramAfter.
  eapply denotes_param with (n:=key) (d:=W 1).
  - exact (append_level_fresh graph scratch (NodeParam key) (W 1)
      (decode (makeHandle (constructorSchema CParam) (levelTierWord scratch)
        (count (constructorSchema CParam) m (levelTierWord scratch))))
      (count (constructorSchema CParam) m (levelTierWord scratch)) Size Count Bound Open).
  - exact Name.
Qed.

(** Adapted from AguaLArenaParamFullPost. *)
Definition ParamFullPost N names before named value m := exists graph,
  LevelViewsExtend before graph /\ LevelGraphInvariant graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (TreeParam named).
Theorem param_full_post_hit N names graph named value m :
  LevelGraphInvariant graph -> LevelStores graph m ->
  LevelDenotes N names graph value (TreeParam named) -> ParamFullPost N names graph named value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V; exact V|];
    exact (conj Built (conj Stores Value)).
Qed.
Theorem param_full_post_append N names graph named value m mf scratch key :
  LevelGraphInvariant graph -> ConstructorFrame CParam m mf -> LevelStores graph m ->
  LevelGraphInvariant (paramAfter graph m scratch key) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord mf (levelScratchOpen graph)
    (paramRows (persistentLevels (paramAfter graph m scratch key)))
    (paramRows (scratchLevels (paramAfter graph m scratch key))) ->
  LevelDenotes N names (paramAfter graph m scratch key) value (TreeParam named) ->
  ParamFullPost N names graph named value mf.
Proof.
  intros Before Frame Stores Built Own Value; exists (paramAfter graph m scratch key); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 Before).
  - split; [exact Built|]; split; [|exact Value].
    eapply param_after_level_stores; eassumption.
Qed.

(** Adapted from AguaLArenaParamCallFull. *)
Theorem param_call_full_persistent N names graph p name fuel state key named j d values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  names key=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) false (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (W 0) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 0;key;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    ParamFullPost N names graph named (makeHandle (constructorSchema CParam) (W 0) i) (heap final).
Proof.
  intros Stores Built Obs Name Store Probe Lookup Run.
  destruct (param_graph_call_persistent graph p name fuel state key j d values final Built Obs Store Probe Lookup Run)
    as [Values [Locals [Bound [Appended [Observed Post]]]]].
  exists (count (constructorSchema CParam) (heap state) (W 0));
    split; [exact Values|]; split; [exact Locals|].
  assert (Frame:ConstructorFrame CParam (heap state) (heap final)).
  { eapply (word_call_protected p name fuel CParam state (W 0) key j d values final); [reflexivity|reflexivity| |exact Probe|exact Lookup|exact Run].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 Store))))). }
  assert (Mode:levelScratchOpen graph=false).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply param_full_post_append; [exact Built|exact Frame|exact Stores|exact Appended| |].
  - rewrite Mode; exact Post.
  -
  exact (param_graph_denotes N names graph (heap state) false key named Built Obs Name Bound
    ltac:(discriminate)).
Qed.

Theorem param_call_full_scratch N names graph p name fuel state key named j d values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  names key=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) true (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (W 1) (fnvWord key) key=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  invoke p (exec p fuel) name [W 1;key;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    ParamFullPost N names graph named (makeHandle (constructorSchema CParam) (W 1) i) (heap final).
Proof.
  intros Stores Built Obs Name Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof Store as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (param_graph_call_scratch graph p name fuel state key j d values final true Built Obs Store Probe Lookup Run)
    as [Values [Locals [Bound [Appended [Observed Post]]]]].
  exists (count (constructorSchema CParam) (heap state) (W 1));
    split; [exact Values|]; split; [exact Locals|].
  assert (Frame:ConstructorFrame CParam (heap state) (heap final)).
  { eapply (word_call_protected p name fuel CParam state (W 1) key j d values final); [reflexivity|reflexivity| |exact Probe|exact Lookup|exact Run].
    exact (proj2 (proj2 (proj2 (proj2 (proj2 Store))))). }
  assert (Mode:levelScratchOpen graph=true).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 Store)). }
  eapply param_full_post_append; [exact Built|exact Frame|exact Stores|exact Appended| |].
  - rewrite Mode; exact Post.
  -
  exact (param_graph_denotes N names graph (heap state) true key named Built Obs Name Bound
    (fun _=>Open)).
Qed.

(** Adapted from AguaLArenaParamPushFull. *)
Theorem param_push_full N names graph p name fuel state named j d r final scratch base :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  names (locals state 0)=Some named ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord
    (heap state) scratch (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  locals state 5=j -> base=makeHandle (constructorSchema CParam) (levelTierWord scratch) (W 0) ->
  keyedProbe (slotArray (constructorSchema CParam)) (heap state) (levelTierWord scratch)
    (fnvWord (locals state 0)) (locals state 0)=[W 0;W 0;j;d] ->
  lookup p name=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ ParamFullPost N names graph named (add base (locals final 4)) (heap final).
Proof.
  intros Stores Built Obs Name Store J Base Probe Lookup; cbn [wordPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (param_call_full_scratch N names graph p name fuel state (locals state 0) named j d values mid Stores Built Obs Name Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (ParamFullPost N names graph named (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
  - destruct (param_call_full_persistent N names graph p name fuel state (locals state 0) named j d values mid Stores Built Obs Name Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (ParamFullPost N names graph named (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
Qed.

(** Adapted from AguaLArenaParamScratchFull. *)
Local Opaque U W keyedProbe.
Theorem param_scratch_full N names graph p fuel findName pushName sb s named r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) -> names (locals s 0)=Some named ->
  locals s 1=fnvWord (locals s 0) -> sb=makeHandle (constructorSchema CParam) (W 1) (W 0) ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) true
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ParamFullPost N names graph named value (heap final).
Proof.
  intros Stores Built Obs Child Hash Base Store Find Push Run.
  pose proof Store as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold wordScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CParam) p fuel findName (W 1) s
    (paramRows (scratchLevels graph)) signal mid Hash Find Scratch Layout1 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (ParamFullPost N names graph named (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply param_full_post_hit; [exact Built|exact Stores|].
    exact (param_probe_denotes N names graph (heap s) (W 1) i (locals s 0) named j d eq_refl
      Scratch Layout1 (eq_sym Probe) Found Open Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (wordPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe 15 (heap ready) (W 1) (fnvWord (locals ready 0)) (locals ready 0)=
      [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
    destruct (param_push_full N names graph p pushName fuel ready named (locals ready 5) d signal after true sb
      Stores Built Obs Child Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 4)); exact (conj eq_refl Post).
Qed.

(** Adapted from AguaLArenaParamInternFull. *)
Local Opaque U W keyedProbe.
Theorem param_intern_full N names graph p fuel findName pushName pb sb s named on r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) -> names (locals s 0)=Some named ->
  WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap s) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  step p (exec p fuel) (wordInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ ParamFullPost N names graph named value (heap final).
Proof.
  intros Stores Built Obs Child [PB SB] Store Find Push Run.
  pose proof Store as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  change (step p (exec p fuel) (Seq (wordFindCall findName (W 0)) (Seq (wordHit pb)
    (Seq (Ite wordOpen (wordScratch findName pushName sb) Skip) (Seq (wordPushCall pushName (W 0)) (wordReturn pb)))))
    (setLoc s 1 (fnvWord (locals s 0)))=Ok (r,final)) in Run.
  set (start:=setLoc s 1 (fnvWord (locals s 0))) in *.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (wordFindCall findName (W 0)) start) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (word_find_call word LevelKind (constructorSchema CParam) p fuel findName (W 0) start
    (paramRows (persistentLevels graph)) signal mid eq_refl Find Persistent Layout0 Call)
    as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite word_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    change (ParamFullPost N names graph named (add pb i) (heap s)).
    rewrite PB,<-handle_from_base; eapply param_full_post_hit; [exact Built|exact Stores|].
    exact (param_probe_denotes N names graph (heap s) (W 0) i (locals s 0) named j d eq_refl
      Persistent Layout0 (eq_sym Probe) Found eq_refl Child).
  - rewrite word_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs start [3%nat;4%nat;5%nat;6%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC wordOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply word_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (wordScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (param_scratch_full N names graph p fuel findName pushName sb ready named signal after
        Stores Built Obs Child eq_refl SB Store Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final.
      exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (wordPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe 15 (heap ready) (W 0) (fnvWord (locals ready 0)) (locals ready 0)=
        [W 0;W 0;locals ready 5;d]) by (symmetry; exact Probe).
      destruct (param_push_full N names graph p pushName fuel ready named (locals ready 5) d signal after false pb
        Stores Built Obs Child Store eq_refl PB MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite word_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 4)); exact (conj eq_refl Post).
Qed.

(** Adapted from AguaLArenaParamInvokeFull. *)
Theorem param_invoke_full N names graph p fuel name findName pushName pb sb state key named on values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) -> names key=Some named ->
  WordBases (constructorSchema CParam) pb sb ->
  WordStore word LevelKind (constructorSchema CParam) fnvWord (heap state) on
    (paramRows (persistentLevels graph)) (paramRows (scratchLevels graph)) ->
  lookup p findName=Some (exactKeyedFind 15 1) ->
  lookup p pushName=Some (completeWordPush (constructorSchema CParam)) ->
  lookup p name=Some (exactWordIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [key] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ ParamFullPost N names graph named value (heap final).
Proof.
  intros Stores Built Obs Child Bases Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactWordIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (wordInternBody findName pushName pb sb)
    (State (heap state) (localsInit [key]))=Ok (r,last)) in Body.
  destruct (param_intern_full N names graph p fuel findName pushName pb sb
    (State (heap state) (localsInit [key])) named on r last Stores Built Obs Child Bases Store Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.

End AguaLPendingRomParamInvoke.
Print Assumptions AguaLPendingRomParamInvoke.param_invoke_full.
