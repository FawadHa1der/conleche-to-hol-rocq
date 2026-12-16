(** Actual binary intern protocol, including scratch hits and insertions.
    The physical metadata lemma proves the graph invariant directly after
    an append. Existing child denotations suffice, without requiring that
    the initial state has an empty scratch history. The result retains
    all five stores, all earlier views and the returned tree. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words
  AguaL AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical
  AguaLArenaLevelFreshView AguaLArenaLevelDenotationBounds AguaLArenaBinaryLevelObservation
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelFreshRows AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation
  AguaLArenaLevelStores AguaLArenaLevelMetadataSemantics AguaLArenaBinaryLevelStores
  AguaLArenaPackedInternCode AguaLArenaWordInternModel AguaLArenaTable AguaLArenaPairFind
  AguaLArenaPairFields AguaLArenaFindRenaming AguaLArenaPackedInternControl AguaLArenaPackedInternFind
  AguaLArenaBinaryProbeDenotation AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
  AguaLStage.
Import ListNotations AguaLArenaLevelPhysicalAppend AguaLArenaLevelMetadataPreservation X64Words AguaL
  AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaRelation AguaLArenaKeyedProbe
  AguaLArenaPackKey AguaLArenaGrowHash AguaLArenaHandleTagTable AguaLArenaColumnPackedRelation
  AguaLArenaPairColumnCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelGraph AguaLArenaLevelGraphAppend AguaLArenaLevelGraphClosed AguaLArenaLevelPhysical
  AguaLArenaLevelFreshView AguaLArenaLevelDenotationBounds AguaLArenaBinaryLevelObservation
  AguaLArenaLevelGraphExtension AguaLArenaLevelDenotation AguaLArenaLevelDenotationExtension
  AguaLArenaLevelFreshRows AguaLArenaBinaryCallConstruction AguaLArenaBinaryFreshDenotation
  AguaLArenaLevelStores AguaLArenaLevelMetadataSemantics AguaLArenaBinaryLevelStores
  AguaLArenaPackedInternCode AguaLArenaWordInternModel AguaLArenaTable AguaLArenaPairFind
  AguaLArenaPairFields AguaLArenaFindRenaming AguaLArenaPackedInternControl AguaLArenaPackedInternFind
  AguaLArenaBinaryProbeDenotation AguaLArenaPairLevelInternCode AguaLArenaPairLevelInternPrepare
  AguaLStage.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomBinaryInvoke.
Local Opaque U W.

(** Adapted from AguaLArenaBinaryCallConstruction. *)
Theorem binary_graph_call_persistent graph imax p name fuel state a b j d values final :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelPresent graph a -> LevelPresent graph b ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) false (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;a;b;j] state=Ok (values,final) ->
  values=[count (constructorSchema (binaryConstructor imax)) (heap state) (W 0)] /\ locals final=locals state /\
  U (count (constructorSchema (binaryConstructor imax)) (heap state) (W 0))<nodeCapacity (constructorSchema (binaryConstructor imax)) /\
  LevelGraphInvariant (binaryAfter graph (heap state) imax false a b) /\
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
    apply (physical_append_level_invariant graph (heap state)); [exact Built|exact Obs|destruct imax; exact (conj ChildA ChildB)].
  - split.
    + unfold binaryAfter; rewrite <-with_binary_graph_persistent.
      eapply binary_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
    + destruct imax; exact Post.
Qed.

Theorem binary_graph_call_scratch graph imax p name fuel state a b j d values final on :
  LevelGraphInvariant graph -> LevelObserved graph (heap state) -> LevelPresent graph a -> LevelPresent graph b ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;a;b;j] state=Ok (values,final) ->
  values=[count (constructorSchema (binaryConstructor imax)) (heap state) (W 1)] /\ locals final=locals state /\
  U (count (constructorSchema (binaryConstructor imax)) (heap state) (W 1))<nodeCapacity (constructorSchema (binaryConstructor imax)) /\
  LevelGraphInvariant (binaryAfter graph (heap state) imax true a b) /\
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
    apply (physical_append_level_invariant graph (heap state)); [exact Built|exact Obs|destruct imax; exact (conj ChildA ChildB)].
  - split.
    + unfold binaryAfter; rewrite <-with_binary_graph_scratch.
      eapply binary_frame_level_observed; [exact Frame|reflexivity|exact Obs|exact Post].
    + destruct imax; exact Post.
Qed.

(** Adapted from AguaLArenaBinaryFreshDenotation. *)
Theorem binary_graph_denotes N names graph m imax scratch a b left right :
  LevelGraphInvariant graph -> LevelObserved graph m ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  U (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))<
    nodeCapacity (constructorSchema (binaryConstructor imax)) ->
  (scratch=true -> levelScratchOpen graph=true) ->
  LevelDenotes N names (binaryAfter graph m imax scratch a b)
    (makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch)
      (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))) (binaryTree N imax left right).
Proof.
  intros Built Obs A B Bound Open; destruct Built as [Size Rest].
  assert (Count:U (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))=
    Z.of_nat (levelNodeCount (levelSelectedRows graph scratch) (binaryNode imax a b))).
  { destruct Obs as [_ [P S]]; destruct scratch,imax;
      [exact (imax_count _ _ _ S)|exact (max_count _ _ _ S)|exact (imax_count _ _ _ P)|exact (max_count _ _ _ P)]. }
  assert (Fits:U (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))<67108864).
  { destruct imax; exact Bound. }
  assert (View:levelView (binaryAfter graph m imax scratch a b)
    (makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch)
      (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch)))=
      Some (binaryNode imax a b,pairHasParam arenaTagTable m a b)).
  { pose proof (append_level_fresh graph scratch (binaryNode imax a b) (pairHasParam arenaTagTable m a b)
      (decode (makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch)
        (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch))))
      (count (constructorSchema (binaryConstructor imax)) m (levelTierWord scratch)) Size Count Fits Open) as Fresh.
    destruct imax; exact Fresh. }
  assert (Views:LevelViewsExtend graph (binaryAfter graph m imax scratch a b)).
  { apply level_graph_views_extend; apply append_level_graph_extend; exact Size. }
  pose proof (level_denotes_extend N names names graph _ a left (fun _ _ E=>E) Views A) as A'.
  pose proof (level_denotes_extend N names names graph _ b right (fun _ _ E=>E) Views B) as B'.
  destruct imax; [eapply denotes_imax|eapply denotes_max]; eassumption.
Qed.

(** Adapted from AguaLArenaBinaryFullPost. *)
Definition BinaryFullPost N names imax before left right value m := exists graph,
  LevelViewsExtend before graph /\ LevelGraphInvariant graph /\ LevelStores graph m /\
  LevelDenotes N names graph value (binaryTree N imax left right).
Theorem binary_full_post_hit N names imax graph left right value m :
  LevelGraphInvariant graph -> LevelStores graph m ->
  LevelDenotes N names graph value (binaryTree N imax left right) -> BinaryFullPost N names imax graph left right value m.
Proof.
  intros Built Stores Value; exists graph; split; [intros h n d V;exact V|]; exact (conj Built (conj Stores Value)).
Qed.
Theorem binary_full_post_append N names imax graph left right value m mf scratch a b :
  LevelGraphInvariant graph -> LevelGraphInvariant (binaryAfter graph m imax scratch a b) ->
  LevelStores (binaryAfter graph m imax scratch a b) mf ->
  LevelDenotes N names (binaryAfter graph m imax scratch a b) value (binaryTree N imax left right) ->
  BinaryFullPost N names imax graph left right value mf.
Proof.
  intros Before Built Stores Value; exists (binaryAfter graph m imax scratch a b); split.
  - apply level_graph_views_extend; apply append_level_graph_extend.
    exact (proj1 Before).
  - exact (conj Built (conj Stores Value)).
Qed.

(** Adapted from AguaLArenaBinaryCallFull. *)
Theorem binary_call_full_persistent N names graph imax p name fuel state a b left right j d values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) false (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 0) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 0;a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    BinaryFullPost N names imax graph left right (makeHandle (constructorSchema (binaryConstructor imax)) (W 0) i) (heap final).
Proof.
  intros Stores Built Obs A B Store Probe Lookup Run.
  destruct (binary_graph_call_persistent graph imax p name fuel state a b j d values final Built Obs
    (level_denotes_view N names graph a left A) (level_denotes_view N names graph b right B) Store Probe Lookup Run)
    as [Values [Locals [Bound [Appended [Observed Post]]]]].
  exists (count (constructorSchema (binaryConstructor imax)) (heap state) (W 0));
    split; [exact Values|]; split; [exact Locals|].
  pose proof (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state (W 0) a b j d values final (constructor_schema_wf _) ltac:(destruct imax;reflexivity)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    eq_refl (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Run) as [_ Frame].
  assert (Mode:levelScratchOpen graph=false).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
  assert (All:LevelStores (binaryAfter graph (heap state) imax false a b) (heap final)).
  { eapply (binary_after_level_stores graph (heap state) (heap final) imax false (W 0) a b j);
      [reflexivity|exact Stores|exact Frame|].
    rewrite Mode; exact Post. }
  eapply binary_full_post_append; [exact Built|exact Appended|exact All|].
  exact (binary_graph_denotes N names graph (heap state) imax false a b left right Built Obs A B Bound
    ltac:(discriminate)).
Qed.

Theorem binary_call_full_scratch N names graph imax p name fuel state a b left right j d values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) true (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (W 1) (fnvPair a b) (packKey a b)=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  invoke p (exec p fuel) name [W 1;a;b;j] state=Ok (values,final) ->
  exists i,values=[i] /\ locals final=locals state /\
    BinaryFullPost N names imax graph left right (makeHandle (constructorSchema (binaryConstructor imax)) (W 1) i) (heap final).
Proof.
  intros Stores Built Obs A B Store Probe Lookup Run.
  assert (Open:levelScratchOpen graph=true).
  { pose proof (proj1 Store) as [_ [Flag _]]; rewrite <-(proj1 Obs); exact Flag. }
  destruct (binary_graph_call_scratch graph imax p name fuel state a b j d values final true Built Obs
    (level_denotes_view N names graph a left A) (level_denotes_view N names graph b right B) Store Probe Lookup Run)
    as [Values [Locals [Bound [Appended [Observed Post]]]]].
  exists (count (constructorSchema (binaryConstructor imax)) (heap state) (W 1));
    split; [exact Values|]; split; [exact Locals|].
  pose proof (pair_column_call_frame p name fuel (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    state (W 1) a b j d values final (constructor_schema_wf _) ltac:(destruct imax;reflexivity)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    eq_refl (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Lookup Run) as [_ Frame].
  assert (Mode:levelScratchOpen graph=true).
  { rewrite <-(proj1 Obs); exact (proj1 (proj2 (proj1 Store))). }
  assert (All:LevelStores (binaryAfter graph (heap state) imax true a b) (heap final)).
  { eapply (binary_after_level_stores graph (heap state) (heap final) imax true (W 1) a b j);
      [reflexivity|exact Stores|exact Frame|].
    rewrite Mode; exact Post. }
  eapply binary_full_post_append; [exact Built|exact Appended|exact All|].
  exact (binary_graph_denotes N names graph (heap state) imax true a b left right Built Obs A B Bound
    (fun _=>Open)).
Qed.

(** Adapted from AguaLArenaBinaryPushFull. *)
Theorem binary_push_full N names graph imax p name fuel state left right j d r final scratch base :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph (locals state 0) left -> LevelDenotes N names graph (locals state 1) right ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) scratch (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  locals state 6=j -> base=makeHandle (constructorSchema (binaryConstructor imax)) (levelTierWord scratch) (W 0) ->
  keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap state) (levelTierWord scratch)
    (fnvPair (locals state 0) (locals state 1)) (packKey (locals state 0) (locals state 1))=[W 0;W 0;j;d] ->
  lookup p name=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (packedPushCall name (levelTierWord scratch)) state=Ok (r,final) ->
  r=Normal /\ BinaryFullPost N names imax graph left right (add base (locals final 5)) (heap final).
Proof.
  intros Stores Built Obs A B Store J Base Probe Lookup; cbn [packedPushCall step evalArgs evalE bind]; rewrite J.
  destruct (invoke p (exec p fuel) name [levelTierWord scratch;locals state 0;locals state 1;j] state)
    as [[values mid]|err] eqn:Call; cbn [bind]; [|discriminate].
  destruct scratch.
  - destruct (binary_call_full_scratch N names graph imax p name fuel state (locals state 0) (locals state 1)
      left right j d values mid Stores Built Obs A B Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
  - destruct (binary_call_full_persistent N names graph imax p name fuel state (locals state 0) (locals state 1)
      left right j d values mid Stores Built Obs A B Store Probe Lookup Call) as [i [Values [Locals Post]]].
    subst values; intro Run; injection Run as Signal Output; subst r final; split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add base i) (heap mid)).
    rewrite Base,<-handle_from_base; exact Post.
Qed.

(** Adapted from AguaLArenaBinaryScratchFull. *)
Local Opaque U W keyedProbe.
Theorem binary_scratch_full N names graph imax p fuel findName pushName sb s left right r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  LevelDenotes N names graph (locals s 0) left -> LevelDenotes N names graph (locals s 1) right ->
  locals s 2=fnvPair (locals s 0) (locals s 1) -> sb=makeHandle (constructorSchema (binaryConstructor imax)) (W 1) (W 0) ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) true (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (packedScratch findName pushName sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Hash Base Store Find Push Run.
  pose proof (proj1 Store) as [_ [Flag [Persistent [Scratch [Layout0 Layout1]]]]].
  assert (Open:levelScratchOpen graph=true) by (rewrite <-(proj1 Obs); exact Flag).
  unfold packedScratch in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 1)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 1) s
    (binaryRows (scratchLevels graph) imax) signal mid Hash
    (level_denotes_bound N names graph (locals s 0) left A) (level_denotes_bound N names graph (locals s 1) right B)
    Find Scratch Layout1 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add sb i); split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add sb i) (heap s)).
    rewrite Base,<-handle_from_base; eapply binary_full_post_hit; [exact Built|exact Stores|].
    exact (binary_probe_denotes N names graph imax (heap s) (W 1) i (locals s 0) (locals s 1) left right j d eq_refl
      Scratch Layout1 (eq_sym Probe) Found Open A B).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (step p (exec p fuel) (packedPushCall pushName (W 1)) ready) as [[signal after]|err] eqn:Allocated;
      cbn [bind] in Run; [|discriminate].
    assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 1)
      (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
      [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
    destruct (binary_push_full N names graph imax p pushName fuel ready left right (locals ready 6) d signal after true sb
      Stores Built Obs A B Store eq_refl Base MissProbe Push Allocated) as [Signal Post].
    subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
    exists (add sb (locals after 5)); exact (conj eq_refl Post).
Qed.

(** Adapted from AguaLArenaBinaryInternFull. *)
Local Opaque U W keyedProbe.
Theorem binary_intern_full_tail N names graph imax p fuel findName pushName pb sb s left right on r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  LevelDenotes N names graph (locals s 0) left -> LevelDenotes N names graph (locals s 1) right ->
  locals s 2=fnvPair (locals s 0) (locals s 1) -> WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (pairLevelInternTail findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Hash [PB SB] Store Find Push Run.
  pose proof (proj1 Store) as [_ [Open [Persistent [Scratch [Layout0 Layout1]]]]].
  unfold pairLevelInternTail in Run; cbn [step] in Run.
  destruct (step p (exec p fuel) (packedFindCall findName (W 0)) s) as [[signal mid]|err] eqn:Call;
    cbn [bind] in Run; [|discriminate].
  destruct (packed_find_call word LevelKind (constructorSchema (binaryConstructor imax)) p fuel findName (W 0) s
    (binaryRows (persistentLevels graph) imax) signal mid Hash
    (level_denotes_bound N names graph (locals s 0) left A) (level_denotes_bound N names graph (locals s 1) right B)
    Find Persistent Layout0 Call) as [values [Signal [Output [Probe Result]]]].
  subst signal mid; destruct Result as [[i [j [d [Values Found]]]]|[j [d [Values Missing]]]]; rewrite Values in Run,Probe.
  - rewrite packed_hit_one in Run by reflexivity; cbn [bind] in Run.
    injection Run as Signal Output; subst r final.
    exists (add pb i); split; [reflexivity|].
    change (BinaryFullPost N names imax graph left right (add pb i) (heap s)).
    rewrite PB,<-handle_from_base; eapply binary_full_post_hit; [exact Built|exact Stores|].
    exact (binary_probe_denotes N names graph imax (heap s) (W 0) i (locals s 0) (locals s 1) left right j d eq_refl
      Persistent Layout0 (eq_sym Probe) Found eq_refl A B).
  - rewrite packed_hit_zero in Run by reflexivity; cbn [bind step] in Run.
    set (ready:=setLocs s [4%nat;5%nat;6%nat;7%nat] [W 0;W 0;j;d]) in *.
    destruct (evalC packedOpen ready) as [opened|err] eqn:Opened; cbn [bind] in Run; [|discriminate].
    assert (On:opened=on) by (apply packed_open_read with (s:=ready); assumption).
    subst opened; destruct on.
    + destruct (step p (exec p fuel) (packedScratch findName pushName sb) ready) as [[signal after]|err] eqn:Branch;
        cbn [bind] in Run; [|discriminate].
      destruct (binary_scratch_full N names graph imax p fuel findName pushName sb ready left right signal after
        Stores Built Obs A B Hash SB Store Find Push Branch) as [value [Signal Post]].
      subst signal; injection Run as Signal Output; subst r final; exists value; exact (conj eq_refl Post).
    + cbn [step bind] in Run.
      destruct (step p (exec p fuel) (packedPushCall pushName (W 0)) ready) as [[signal after]|err] eqn:Allocated;
        cbn [bind] in Run; [|discriminate].
      assert (MissProbe:keyedProbe (slotArray (constructorSchema (binaryConstructor imax))) (heap ready) (W 0)
        (fnvPair (locals ready 0) (locals ready 1)) (packKey (locals ready 0) (locals ready 1))=
        [W 0;W 0;locals ready 6;d]) by (symmetry; exact Probe).
      destruct (binary_push_full N names graph imax p pushName fuel ready left right (locals ready 6) d signal after false pb
        Stores Built Obs A B Store eq_refl PB MissProbe Push Allocated) as [Signal Post].
      subst signal; rewrite packed_return in Run; injection Run as Signal Output; subst r final.
      exists (add pb (locals after 5)); exact (conj eq_refl Post).
Qed.
Theorem binary_intern_full_body N names graph imax p fuel findName pushName pb sb s left right on r final :
  LevelStores graph (heap s) -> LevelGraphInvariant graph -> LevelObserved graph (heap s) ->
  LevelDenotes N names graph (locals s 0) left -> LevelDenotes N names graph (locals s 1) right ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap s) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  step p (exec p fuel) (pairLevelInternBody findName pushName pb sb) s=Ok (r,final) ->
  exists value,r=Returned [value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Bases Store Find Push Run.
  destruct (pair_level_intern_prepare p (exec p fuel) findName pushName pb sb s r final Run) as [GuardA [GuardB Tail]].
  exact (binary_intern_full_tail N names graph imax p fuel findName pushName pb sb
    (setLoc s 2 (fnvPair (locals s 0) (locals s 1))) left right on r final
    Stores Built Obs A B eq_refl Bases Store Find Push Tail).
Qed.

(** Adapted from AguaLArenaBinaryInvokeFull. *)
Theorem binary_invoke_full N names graph imax p fuel name findName pushName pb sb state a b left right on values final :
  LevelStores graph (heap state) -> LevelGraphInvariant graph -> LevelObserved graph (heap state) ->
  LevelDenotes N names graph a left -> LevelDenotes N names graph b right ->
  WordBases (constructorSchema (binaryConstructor imax)) pb sb ->
  PackedColumnStore word LevelKind (constructorSchema (binaryConstructor imax)) (binaryColumn imax) (W 0) (fun x=>x) fnvPair
    (heap state) on (binaryRows (persistentLevels graph) imax) (binaryRows (scratchLevels graph) imax) ->
  lookup p findName=Some (exactKeyedFind (slotArray (constructorSchema (binaryConstructor imax))) 2) ->
  lookup p pushName=Some (completePairColumnPush (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable) ->
  lookup p name=Some (exactPairLevelIntern findName pushName pb sb) ->
  invoke p (exec p fuel) name [a;b] state=Ok (values,final) ->
  locals final=locals state /\ exists value,values=[value] /\ BinaryFullPost N names imax graph left right value (heap final).
Proof.
  intros Stores Built Obs A B Bases Store Find Push Lookup Run.
  apply invoke_body with (fd:=exactPairLevelIntern findName pushName pb sb) in Run; [|exact Lookup].
  destruct Run as [r [last [Body [Values Output]]]]; destruct fuel as [|fuel]; [discriminate|].
  change (step p (exec p fuel) (pairLevelInternBody findName pushName pb sb)
    (State (heap state) (localsInit [a;b]))=Ok (r,last)) in Body.
  destruct (binary_intern_full_body N names graph imax p fuel findName pushName pb sb
    (State (heap state) (localsInit [a;b])) left right on r last Stores Built Obs A B Bases Store Find Push Body)
    as [value [Signal Post]].
  subst r; cbn [retVal] in Values; subst final; split; [reflexivity|].
  exists value; exact (conj Values Post).
Qed.

End AguaLPendingRomBinaryInvoke.
Print Assumptions AguaLPendingRomBinaryInvoke.binary_invoke_full.
