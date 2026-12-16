(** Call-site and miss-slot certificates for arbitrary roots. They apply
    to all prefixes under the ROM decoders, including recursive calls
    in the expression parser. Reuse the existing all-program checks. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import AguaLPendingPinUnary AguaLPendingPinBinary AguaLPendingPinZero
  AguaLPendingPinString AguaLPendingPinParam AguaLPendingPinSucc AguaLPendingLqPath X64Words AguaL
  AguaLBceLoads AguaLArenaProbe AguaLArenaGrowHash AguaLArenaFindRenaming AguaLArenaKeyedProbe
  AguaLArenaKeyedFindCall AguaLArenaWordInternCode AguaLArenaWordInternControl AguaLPendingPinLiteral
  AguaLPendingPinAnon AguaLPendingPinGuarded AguaCheckerSourceProgram AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaLevelGraph AguaLArenaLevelGraphAppend
  AguaLArenaLevelGraphExtension AguaLArenaLevelGraphClosed AguaLArenaLevelMetadataPreservation
  AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores AguaLArenaNameLevelInvariant
  AguaLPendingGraphState AguaLPendingPinTargets AguaLArenaPackKey AguaLArenaPackedInternCode
  AguaLArenaPackedInternControl AguaLArenaPackedInternPrepare AguaLArenaPairLevelInternCode
  AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame AguaLArenaLevelDenotationBounds
  AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation AguaLArenaBinaryCallConstruction
  AguaLArenaBinaryLevelStores AguaLPendingPinPushes AguaLPendingLevelMax AguaLPendingLevelIMax
  AguaLStage AguaLBceState AguaLArenaMemory AguaLArenaStoreProbe AguaLArenaNullaryFind
  AguaLArenaFindReady AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNameGraph
  AguaLArenaNamePhysical AguaLArenaNameStores AguaLArenaLevelPhysical AguaLArenaNullaryPushLogical
  AguaLArenaLevelMetadataEquations AguaLArenaZeroCallConstruction AguaLArenaZeroLevelStores
  AguaLArenaZeroPushCallNames AguaCheckerNullaryFind AguaCheckerNullaryPush AguaCheckerNullaryIntern
  AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend AguaLArenaNamePoolBytes
  AguaLArenaNameStringHash AguaLArenaNameStringRelation AguaLArenaStringFindReady
  AguaLArenaStringInternCode AguaLArenaStringInternHash AguaLArenaStringInternControl
  AguaLArenaStringCallStores AguaLArenaStringFreshDenotation AguaCheckerStringRead AguaCheckerStringFind
  AguaCheckerStringPush AguaCheckerStringIntern AguaLArenaWordPushInvoke AguaLArenaWordCallProtected
  AguaLArenaParamCallConstruction AguaLArenaParamLevelStores AguaLPendingLevelParam
  AguaLArenaLevelColumnPushInvoke AguaLArenaLevelColumnCallFrame AguaLArenaSuccCallConstruction
  AguaLArenaSuccLevelStores AguaLPendingLevelSucc.
Import ListNotations AguaLPendingLqPath X64Words AguaL AguaLBceLoads AguaLArenaProbe AguaLArenaGrowHash
  AguaLArenaFindRenaming AguaLArenaKeyedProbe AguaLArenaKeyedFindCall AguaLArenaWordInternCode
  AguaLArenaWordInternControl AguaLPendingPinLiteral AguaLPendingPinGuarded AguaLArenaHandle
  AguaLArenaSchema AguaLArenaSchemas AguaLArenaHandleTagTable AguaLArenaLevelGraph
  AguaLArenaLevelGraphAppend AguaLArenaLevelGraphExtension AguaLArenaLevelGraphClosed
  AguaLArenaLevelMetadataPreservation AguaLArenaLevelPhysicalAppend AguaLArenaLevelStores
  AguaLArenaNameLevelInvariant AguaLPendingGraphState AguaLPendingPinTargets AguaLArenaPackKey
  AguaLArenaPackedInternCode AguaLArenaPackedInternControl AguaLArenaPackedInternPrepare
  AguaLArenaPairLevelInternCode AguaLArenaPairColumnPushInvoke AguaLArenaPairColumnCallFrame
  AguaLArenaLevelDenotationBounds AguaLArenaColumnPackedRelation AguaLArenaBinaryLevelObservation
  AguaLArenaBinaryCallConstruction AguaLArenaBinaryLevelStores AguaLPendingPinPushes AguaLStage
  AguaLBceState AguaLArenaMemory AguaLArenaStoreProbe AguaLArenaNullaryFind AguaLArenaFindReady
  AguaLArenaNullaryInternCode AguaLArenaNullaryInternControl AguaLArenaNameGraph AguaLArenaNamePhysical
  AguaLArenaNameStores AguaLArenaLevelPhysical AguaLArenaNullaryPushLogical
  AguaLArenaLevelMetadataEquations AguaLArenaZeroCallConstruction AguaLArenaZeroLevelStores
  AguaLArenaZeroPushCallNames AguaLArenaNameGraphExtension AguaLArenaNameGraphAppend
  AguaLArenaNamePoolBytes AguaLArenaNameStringHash AguaLArenaNameStringRelation
  AguaLArenaStringFindReady AguaLArenaStringInternCode AguaLArenaStringInternHash
  AguaLArenaStringInternControl AguaLArenaStringCallStores AguaLArenaStringFreshDenotation
  AguaLArenaWordPushInvoke AguaLArenaWordCallProtected AguaLArenaParamCallConstruction
  AguaLArenaParamLevelStores AguaLArenaLevelColumnPushInvoke
  AguaLArenaLevelColumnCallFrame AguaLArenaSuccCallConstruction AguaLArenaSuccLevelStores.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingRomProbes.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Section Prefix.
Variable G : string -> mem -> list word -> Prop.
Variable proc : string.
Hypothesis Alt : forall f m vs, String.eqb f proc = false -> G f m vs.

Theorem restrict root fuel actual initial owner n c s :
  Bodies G proc -> Reach root fuel actual initial owner n c s -> AtFuel G proc n c s.
Proof.
  intros Support Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Cond|owner k test a s Path IH Cond
    |owner k test a s mid Path IH Cond Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - destruct fuel as [|k]; [exact I|].
    exact (Support root fd k initial actual Lookup).
  - exact (proj1 IH).
  - exact (proj2 IH mid Prefix).
  - destruct value; [exact (proj1 IH)|exact (proj2 IH)].
  - exact (usual G proc Alt k a s IH).
  - destruct k; [exact I|exact IH].
  - destruct k as [|j]; [exact I|].
    exact (Support f fd j (heap s) values Lookup).
Qed.

End Prefix.

Theorem unary_reached (sa:nat) (findName pushName:string) caller pb sb root fuel actual initial owner k outputs args s tail :
  checkAll pushName caller P = true ->
  String.eqb findName pushName = false ->
  lookup P caller = Some (exactWordIntern findName pushName pb sb) ->
  lookup P findName = Some (exactKeyedFind sa 1) ->
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs pushName args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists key j d, tail = [key;j] /\ AguaLPendingPinUnary.Miss sa (heap s) key j d.
Proof.
  intros Checked Ne Code Find Path Args.
  assert (All : Bodies (AguaLPendingPinUnary.Guard sa pushName) pushName).
  { intros f fd n m xs Lookup. destruct (String.eqb f caller) eqn:E.
    - apply String.eqb_eq in E. subst f. rewrite Code in Lookup.
      injection Lookup as Same. subst fd. exact (AguaLPendingPinUnary.intern sa findName pushName n _ pb sb Ne Find).
    - exact (usual (AguaLPendingPinUnary.Guard sa pushName) pushName (AguaLPendingPinUnary.other sa pushName) n (body fd) _
        (AguaLPendingPinGuarded.closed pushName caller P Checked f fd Lookup E)). }
  exact (restrict (AguaLPendingPinUnary.Guard sa pushName) pushName (AguaLPendingPinUnary.other sa pushName) _ _ _ _ _ _ _ _ All Path _ Args eq_refl tail eq_refl).
Qed.
Theorem binary_reached (sa:nat) (findName pushName:string) caller pb sb root fuel actual initial owner k outputs args s tail :
  checkAll pushName caller P = true ->
  String.eqb findName pushName = false ->
  lookup P caller = Some (exactPairLevelIntern findName pushName pb sb) ->
  lookup P findName = Some (exactKeyedFind sa 2) ->
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs pushName args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists a b j d, tail = [a;b;j] /\ AguaLPendingPinBinary.Miss sa (heap s) a b j d.
Proof.
  intros Checked Ne Code Find Path Args.
  assert (All : Bodies (AguaLPendingPinBinary.Guard sa pushName) pushName).
  { intros f fd n m xs Lookup. destruct (String.eqb f caller) eqn:E.
    - apply String.eqb_eq in E. subst f. rewrite Code in Lookup.
      injection Lookup as Same. subst fd. exact (AguaLPendingPinBinary.intern sa findName pushName n _ pb sb Ne Find).
    - exact (usual (AguaLPendingPinBinary.Guard sa pushName) pushName (AguaLPendingPinBinary.other sa pushName) n (body fd) _
        (AguaLPendingPinGuarded.closed pushName caller P Checked f fd Lookup E)). }
  exact (restrict (AguaLPendingPinBinary.Guard sa pushName) pushName (AguaLPendingPinBinary.other sa pushName) _ _ _ _ _ _ _ _ All Path _ Args eq_refl tail eq_refl).
Qed.
(** Adapted from AguaLPendingPinString. *)
Theorem miss_string root fuel actual initial owner k outputs args s tail :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "nstr_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  AguaLPendingPinString.Miss (heap s) tail.
Proof.
  intros Path Args.
  exact (restrict AguaLPendingPinString.Guard "nstr_push" AguaLPendingPinString.other
    _ _ _ _ _ _ _ _ AguaLPendingPinString.bodies Path
    _ Args eq_refl tail eq_refl).
Qed.

Theorem string_target root fuel actual initial owner k outputs args s tail replies t y :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "nstr_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "nstr_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CStr y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (miss_string _ _ _ _ _ _ _ _ _ _ Path Args) as (pre & o & l & h & j & d & Same & Hash & Probe).
  subst tail. pose proof (invariant_names _ _ _ Before) as Names.
  assert (Mode : nameScratchOpen (ng y) = false).
  { rewrite <- (proj1 (proj1 Names)).
    rewrite (proj1 (level_stores_observed _ _ (invariant_levels _ _ _ Before))). exact Off. }
  destruct (string_call_stores_persistent (ng y) P "nstr_push" k s pre o l h j d replies t (W 0)
    Names Mode Hash Probe checker_nstr_push_lookup Run) as (_ & _ & Stores & _).
  exists (stringAfter (ng y) (heap s) false pre (namePoolBytes (heap s) o l) (W 0)).
  split; [exact Stores|].
  apply name_graph_views_extend. unfold stringAfter. apply append_name_graph_extend.
Qed.
(** Adapted from AguaLPendingPinZero. *)
Theorem miss_zero root fuel actual initial owner k outputs args s tail :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "zero_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists j d, tail = [j] /\ AguaLPendingPinZero.Miss (heap s) j d.
Proof.
  intros Path Args. exact (restrict AguaLPendingPinZero.Guard "zero_push" AguaLPendingPinZero.other
    _ _ _ _ _ _ _ _ AguaLPendingPinZero.bodies Path _ Args eq_refl tail eq_refl).
Qed.

Theorem zero_target root fuel actual initial owner k outputs args s tail replies t y :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "zero_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "zero_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CZero y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (miss_zero _ _ _ _ _ _ _ _ _ _ Path Args) as (j & d & Same & Probe). subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Good.
  pose proof (proj1 Stores) as Store. unfold Closed in Off. rewrite Off in Store.
  pose proof Store as [_ [_ [Persistent [_ [Layout0 _]]]]].
  assert (Tier : U (W 0) < 2) by (rewrite U_W; reflexivity).
  pose proof (zero_call_protected P "zero_push" k checker_zero_push_growth s (W 0)
    j d replies t _ Tier Persistent Layout0 Probe checker_zero_push_lookup Run) as Frame.
  destruct (nullary_push_persistent unit word LevelKind (constructorSchema CZero)
    tt P "zero_push" k checker_zero_push_growth s
    (zeroRows (persistentLevels (lg y))) (zeroRows (scratchLevels (lg y))) j d replies t (W 0)
    ltac:(intros [];reflexivity) (constructor_schema_wf CZero) eq_refl
    Store Probe checker_zero_push_lookup Run) as [_ [_ Post]].
  exists (zeroAfter (lg y) false). split.
  - apply (zero_after_level_stores _ _ _ _ Frame Stores). rewrite Off. exact Post.
  - split.
    + exact (append_level_graph_invariant (lg y) false NodeZero
        (decode (makeHandle (constructorSchema CZero) (W 0) (W 0))) Good I).
    + apply level_graph_views_extend. unfold zeroAfter. apply append_level_graph_extend.
      exact (proj1 Good).
Qed.
(** Adapted from AguaLPendingPinParam. *)
Theorem miss_param root fuel actual initial owner k outputs args s tail :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "param_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists key j d, tail = [key;j] /\ AguaLPendingPinUnary.Miss 15 (heap s) key j d.
Proof.
  exact (unary_reached 15 "param_find" "param_push" "intern_param" (W 268435456) (W 2415919104)
    root fuel actual initial owner k outputs args s tail AguaLPendingPinParam.verified eq_refl
    AguaLPendingLevelParam.intern_code AguaLPendingLevelParam.find_code).
Qed.

Theorem param_target root fuel actual initial owner k outputs args s tail replies t y :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "param_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "param_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y -> Target CParam y (heap t).
Proof.
  intros Path Args Run [Before _] Off.
  destruct (miss_param _ _ _ _ _ _ _ _ _ _ Path Args) as (key & j & d & Same & Probe).
  subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Graph.
  pose proof (proj2 (proj2 (proj2 (proj2 Stores)))) as Store.
  unfold Closed in Off. rewrite Off in Store.
  pose proof AguaLPendingLevelParam.push_code as Push.
  destruct (word_push_persistent P "param_push" k word LevelKind (constructorSchema CParam)
    s key j d (W 1) replies t
    (paramRows (persistentLevels (lg y))) (paramRows (scratchLevels (lg y)))
    (constructor_schema_wf CParam) eq_refl Store Probe Push Run) as [_ [_ Post]].
  pose proof (word_call_protected P "param_push" k CParam s (W 0) key j d replies t
    eq_refl eq_refl (proj1 (proj2 (proj2 (proj2 (proj2 Store))))) Probe Push Run) as Frame.
  exists (paramAfter (lg y) (heap s) false key). split.
  - apply (param_after_level_stores (lg y) (heap s) (heap t) false key Frame Stores).
    rewrite Off. exact Post.
  - split.
    + exact (physical_append_level_invariant (lg y) (heap s) false (NodeParam key)
        (decode (makeHandle (constructorSchema CParam) (W 0)
          (count (constructorSchema CParam) (heap s) (W 0))))
        Graph (level_stores_observed _ _ Stores) I).
    + unfold paramAfter. apply level_graph_views_extend.
      apply append_level_graph_extend. exact (proj1 Graph).
Qed.
(** Adapted from AguaLPendingPinSucc. *)
Theorem miss_succ root fuel actual initial owner k outputs args s tail :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "succ_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists key j d, tail = [key;j] /\ AguaLPendingPinUnary.Miss 7 (heap s) key j d.
Proof.
  exact (unary_reached 7 "succ_find" "succ_push" "intern_succ" (W 67108864) (W 2214592512)
    root fuel actual initial owner k outputs args s tail AguaLPendingPinSucc.verified eq_refl
    AguaLPendingLevelSucc.intern_code AguaLPendingLevelSucc.find_code).
Qed.

Theorem succ_target root fuel actual initial owner k outputs args s tail replies t y :
  Reach root fuel actual initial owner (Datatypes.S k) (Call outputs "succ_push" args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) "succ_push" (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y ->
  (forall key j, tail = [key;j] -> LevelPresent (lg y) key) ->
  Target CSucc y (heap t).
Proof.
  intros Path Args Run [Before _] Off Child.
  destruct (miss_succ _ _ _ _ _ _ _ _ _ _ Path Args) as (key & j & d & Same & Probe).
  specialize (Child key j Same). subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Graph.
  pose proof (proj1 (proj2 Stores)) as Store.
  unfold Closed in Off. rewrite Off in Store.
  pose proof AguaLPendingLevelSucc.push_code as Push.
  destruct (level_column_push_persistent P "succ_push" k LevelKind (constructorSchema CSucc)
    55 arenaTagTable s key j d replies t
    (succRows (persistentLevels (lg y))) (succRows (scratchLevels (lg y)))
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) Store Probe Push Run) as [_ [_ Post]].
  destruct (level_column_call_frame P "succ_push" k (constructorSchema CSucc)
    55 arenaTagTable s (W 0) key j d replies t
    (constructor_schema_wf CSucc) eq_refl ltac:(discriminate)
    ltac:(discriminate) ltac:(discriminate) eq_refl
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Push Run) as [_ Frame].
  exists (succAfter (lg y) (heap s) false key). split.
  - apply (succ_after_level_stores (lg y) (heap s) (heap t) false (W 0) key j
      eq_refl Stores Frame).
    rewrite Off. exact Post.
  - split.
    + exact (physical_append_level_invariant (lg y) (heap s) false (NodeSucc key)
        (decode (makeHandle (constructorSchema CSucc) (W 0)
          (count (constructorSchema CSucc) (heap s) (W 0))))
        Graph (level_stores_observed _ _ Stores) Child).
    + unfold succAfter. apply level_graph_views_extend.
      apply append_level_graph_extend. exact (proj1 Graph).
Qed.
(** Adapted from AguaLPendingPinBinary. *)
Theorem miss_binary imax root fuel actual initial owner k outputs args s tail :
  Reach root fuel actual initial owner (Datatypes.S k)
    (Call outputs (procedure (binaryConstructor imax)) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  exists a b j d, tail = [a;b;j] /\
    AguaLPendingPinBinary.Miss (slotArray (constructorSchema (binaryConstructor imax))) (heap s) a b j d.
Proof.
  destruct imax.
  - exact (binary_reached 13 "imax_find" "imax_push" "intern_imax" (W 201326592) (W 2348810240)
      root fuel actual initial owner k outputs args s tail AguaLPendingPinBinary.imax_verified eq_refl
      AguaLPendingLevelIMax.intern_code AguaLPendingLevelIMax.find_code).
  - exact (binary_reached 11 "max_find" "max_push" "intern_max" (W 134217728) (W 2281701376)
      root fuel actual initial owner k outputs args s tail AguaLPendingPinBinary.max_verified eq_refl
      AguaLPendingLevelMax.intern_code AguaLPendingLevelMax.find_code).
Qed.

Theorem binary_target imax root fuel actual initial owner k outputs args s tail replies t y :
  Reach root fuel actual initial owner (Datatypes.S k)
    (Call outputs (procedure (binaryConstructor imax)) args) s ->
  evalArgs args s = Ok (W 0 :: tail) ->
  invoke P (exec P k) (procedure (binaryConstructor imax)) (W 0 :: tail) s = Ok (replies,t) ->
  Observed y (heap s) -> Closed y ->
  (forall a b j, tail = [a;b;j] -> LevelPresent (lg y) a /\ LevelPresent (lg y) b) ->
  Target (binaryConstructor imax) y (heap t).
Proof.
  intros Path Args Run [Before _] Off Children.
  destruct (miss_binary imax _ _ _ _ _ _ _ _ _ _ Path Args) as (a & b & j & d & Same & Probe).
  destruct (Children a b j Same) as [A B]. subst tail.
  pose proof (invariant_levels _ _ _ Before) as Stores.
  pose proof (invariant_graph _ _ _ Before) as Graph.
  pose proof (AguaLPendingPinBinary.stored (lg y) (heap s) imax Stores Off) as Store.
  pose proof (AguaLPendingPinBinary.push_code imax) as Push.
  destruct (pair_column_push_persistent P (procedure (binaryConstructor imax)) k LevelKind
    (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    s a b j d replies t (binaryRows (persistentLevels (lg y)) imax)
    (binaryRows (scratchLevels (lg y)) imax)
    (constructor_schema_wf (binaryConstructor imax)) ltac:(destruct imax;reflexivity)
    (level_present_bound _ _ A) (level_present_bound _ _ B)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate)
    ltac:(destruct imax;discriminate) Store Probe Push Run) as [_ [_ Post]].
  destruct (pair_column_call_frame P (procedure (binaryConstructor imax)) k
    (constructorSchema (binaryConstructor imax)) (binaryColumn imax) arenaTagTable
    s (W 0) a b j d replies t (constructor_schema_wf (binaryConstructor imax))
    ltac:(destruct imax;reflexivity) ltac:(destruct imax;discriminate)
    ltac:(destruct imax;discriminate) ltac:(destruct imax;discriminate) eq_refl
    (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 Store)))))) Probe Push Run) as [_ Frame].
  assert (Kind : constructorKind (binaryConstructor imax) = LevelKind)
    by (destruct imax;reflexivity).
  unfold Target. rewrite Kind.
  exists (binaryAfter (lg y) (heap s) imax false a b). split.
  - apply (binary_after_level_stores (lg y) (heap s) (heap t) imax false (W 0) a b j
      eq_refl Stores Frame).
    unfold Closed in Off. rewrite Off. destruct imax; exact Post.
  - split.
    + unfold binaryAfter. rewrite <-(binary_physical_metadata arenaTagTable (heap s) imax a b).
      refine (physical_append_level_invariant (lg y) (heap s) false (binaryNode imax a b)
        _ Graph (level_stores_observed _ _ Stores) _).
      destruct imax; exact (conj A B).
    + unfold binaryAfter. apply level_graph_views_extend.
      apply append_level_graph_extend. exact (proj1 Graph).
Qed.

End AguaLPendingRomProbes.
Print Assumptions AguaLPendingRomProbes.string_target AguaLPendingRomProbes.zero_target
  AguaLPendingRomProbes.param_target AguaLPendingRomProbes.succ_target
  AguaLPendingRomProbes.binary_target.
