(** No guard traversal changes an arena constructor, name, level, list
    or EREC handle, nor the IW parameter vector. The active memo arrays
    24 and 48 sit below the general hoist-frame cutoff, so preservation
    uses the exact finite footprint proved in GuardWrites. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import AguaLInvariantFrames
  Syntax X64Words AguaL AguaLEnvRec
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant
  AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
  AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaPool
  AguaLFrontNameMeaning AguaLWordStoreFrame AguaLPinVectorMeaning
  AguaLHoistFrame AguaLAllocationFrame AguaLPendingDecode AguaLPendingReadbackGrowth
  AguaLPendingWorker AguaLPendingCoreCalls AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingGuardCalls AguaLPendingGuardReachable AguaLPendingGuardWrites.
Import ListNotations X64Words AguaL AguaLEnvRec
  AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSchemaArrays
  AguaLArenaStoreReadFrame AguaLArenaReadFrameStores AguaLArenaNameLevelInvariant
  AguaLArenaUniverseListPhysical AguaLArenaUniverseListRelation
  AguaLArenaExprObservation AguaLArenaExprReadFrame AguaLArenaPool
  AguaLFrontNameMeaning AguaLWordStoreFrame AguaLPinVectorMeaning
  AguaLHoistFrame AguaLAllocationFrame AguaLPendingDecode AguaLPendingReadbackGrowth
  AguaLPendingWorker AguaLPendingCoreCalls AguaLPendingValueCalls AguaLPendingLevelMemo
  AguaLPendingGuardCalls AguaLPendingGuardReachable AguaLPendingGuardWrites.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingGuardGraphs.

Definition same a := existsb (Nat.eqb (arr a)) arrays = false.

Lemma array m t : Frame m t -> forall a, same a -> words t a = words m a.
Proof.
  intros [Words _] a Other. apply (word_store_arrays _ _ _ Words a).
  intro Inside. unfold same in Other.
  assert (Present : existsb (Nat.eqb (arr a)) arrays = true).
  { apply existsb_exists. exists (arr a). split; [exact Inside|apply Nat.eqb_refl]. }
  rewrite Present in Other. discriminate.
Qed.

Lemma store m t c : Frame m t -> StoreReadFrame (constructorSchema c) m t.
Proof.
  intro F. constructor.
  - exact (word_store_sizes _ _ _ (proj1 F) (tier0 1)).
  - apply (proj2 F). vm_compute. reflexivity.
  - apply (proj2 F). vm_compute. reflexivity.
  - intros x Tier. unfold count.
    destruct (tier_small_cases _ Tier) as [->| ->]; apply (proj2 F);
      destruct c; vm_compute; reflexivity.
  - intro x. split; apply (array m t F); destruct c; reflexivity.
Qed.

Lemma shared names levels m t :
  Frame m t -> NameLevelInvariant names levels m -> NameLevelInvariant names levels t.
Proof.
  intros F Before. apply (AguaLInvariantFrames.invariant_read_frame names levels m t).
  - intro c. exact (store _ _ _ F).
  - apply (array _ _ F). reflexivity.
  - apply (array _ _ F). reflexivity.
  - intro x. apply (array _ _ F). reflexivity.
  - intro x. apply (array _ _ F). reflexivity.
  - intro x. apply (array _ _ F). reflexivity.
  - exact Before.
Qed.

Lemma list_tier rows m t x :
  Frame m t -> U x < 2 ->
  UniverseListTierObserved rows m x -> UniverseListTierObserved rows t x.
Proof.
  intros F Tier [Count Read]. constructor.
  - rewrite (read_frame_count _ _ _ (store m t CLevels F) x Tier). exact Count.
  - intros position value Found. rewrite <- (Read _ _ Found).
    unfold universeListRecord.
    rewrite !(read_framed_field _ _ _ _ _ _ (store m t CLevels F)).
    apply pool_words_arrays_frame; apply (array _ _ F); reflexivity.
Qed.

Lemma lists graph m t :
  Frame m t -> UniverseListsObserved graph m -> UniverseListsObserved graph t.
Proof.
  intros F [Open [Low High]]. split.
  - rewrite (proj2 F (W 1) eq_refl). exact Open.
  - split; [exact (list_tier _ m t (W 0) F eq_refl Low)|exact (list_tier _ m t (W 1) F eq_refl High)].
Qed.

Lemma expressions graph m t :
  Frame m t -> ExprObserved graph m -> ExprObserved graph t.
Proof.
  intros F Before. apply (expr_observed_read_frame graph m t).
  - intro c. exact (store _ _ _ F).
  - intro address. unfold poolRead, readWord.
    rewrite (array m t F (tierA 0 (poolTier address)) eq_refl). reflexivity.
  - exact Before.
Qed.

Lemma growth levels m t :
  Frame m t -> Observed levels m -> Extends levels m levels t.
Proof.
  intros F (names & lists0 & graph & State & Lists & Graph).
  exists names,names,lists0,lists0,graph,graph.
  split; [exact State|]. split; [exact (shared _ _ _ _ F State)|].
  split; [exact Lists|]. split; [exact (lists _ _ _ F Lists)|].
  split; [exact Graph|]. split; [exact (expressions _ _ _ F Graph)|].
  exact (conj (fun _ _ H => H) (conj (fun _ _ _ H => H)
    (conj (fun _ _ H => H) (fun _ _ H => H)))).
Qed.

Lemma preserved levels entry group off len m t :
  Frame m t -> Start entry group levels m off len ->
  Start entry group levels t off len.
Proof.
  intros F (Obs & RowAt & Size & Names).
  pose proof (growth _ _ _ F Obs) as Extend.
  split; [exact (observed _ _ _ _ Extend)|].
  split; [exact (row_frame _ _ _ _ _ _ Extend RowAt)|]. split; [exact Size|].
  intros i n Found. apply (name_frame _ _ _ _ Extend).
  unfold readWord. rewrite (array m t F (tier0 200) eq_refl). exact (Names _ _ Found).
Qed.

Lemma staged entry group v n off len m bounded checkedHeap validated t levels :
  Start entry group levels m off len ->
  Chain group v n off len m bounded checkedHeap validated t ->
  Start entry group levels bounded off len /\
  Start entry group levels checkedHeap off len /\
  Start entry group levels validated off len /\
  Start entry group levels t off len /\ Frame m t.
Proof.
  intros Before [A [B [C D]]].
  pose proof (preserved _ _ _ _ _ _ _ (AguaLPendingGuardWrites.loose _ _ _ _ A) Before) as Bound.
  pose proof (preserved _ _ _ _ _ _ _ (AguaLPendingGuardWrites.free _ _ _ _ B) Bound) as Free.
  pose proof (preserved _ _ _ _ _ _ _ (AguaLPendingGuardWrites.levels _ _ _ _ _ _ C) Free) as Params.
  pose proof (preserved _ _ _ _ _ _ _ (AguaLPendingGuardWrites.resolution _ _ _ _ _ D) Params) as Done.
  exact (conj Bound (conj Free (conj Params (conj Done
    (AguaLPendingGuardWrites.traversals _ _ _ _ _ _ _ _ _ _ A B C D))))).
Qed.

(** The only remaining conclusions about the four traversals are their
    pure boolean interpretations and the unchanged abstract cache relation.
    All physical readbacks below, at every call, are derived. *)
Definition Checks R fe entry group k v g levels base :=
  forall m s x u next,
    Inv R PhysicalExpr entry group m s -> PhysicalLevel m x u ->
    Guards k v g (value_word group) x m next ->
    decVG (erecP m) (Z.to_nat (U g)) = Some group /\
    (exists later, Extends levels base later m) /\
    forall n compared off len loaded bounded checkedHeap validated later,
      k = Datatypes.S (Datatypes.S n) ->
      AguaLPendingLevelMemo.Trace k x (pinned m) m compared ->
      HoistFrame m compared -> AllocationFrame compared loaded ->
      Chain group v n off len loaded bounded checkedHeap validated next ->
      Start entry group later loaded off len ->
      Start entry group later bounded off len ->
      Start entry group later checkedHeap off len ->
      Start entry group later validated off len ->
      Start entry group later next off len -> Frame loaded next ->
      Cache k m x u compared /\ Predicates fe entry /\ R next s.

Theorem required R fe entry group k v g levels base :
  Checks R fe entry group k v g levels base ->
  Required R fe entry group k v g levels base.
Proof.
  intros Sim m s x u next Before Level Calls.
  destruct (Sim _ _ _ _ _ Before Level Calls) as [Decode [Growth Run]].
  split; [exact Decode|]. split; [exact Growth|].
  intros n compared off len loaded bounded checkedHeap validated later
    Fuel Trace Compare Alloc Initial ChainAt.
  destruct (staged _ _ _ _ _ _ _ _ _ _ _ _ Initial ChainAt) as
    (Bound & Free & Params & EndState & F).
  destruct (Run _ _ _ _ _ _ _ _ _ Fuel Trace Compare Alloc ChainAt Initial
    Bound Free Params EndState F) as (Memo & All & CacheAt).
  exact (conj Memo (conj All (conj CacheAt (growth _ _ _ F (proj1 Initial))))).
Qed.
End AguaLPendingGuardGraphs.
Print Assumptions
  AguaLPendingGuardGraphs.growth
  AguaLPendingGuardGraphs.staged
  AguaLPendingGuardGraphs.required.
