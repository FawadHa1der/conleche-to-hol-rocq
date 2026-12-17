(** Source condition at the guarded scratch CLevels row. No property
    of a later promote_l argument, memoized return or destination
    payload is assumed. A typed observed scratch table supplies the
    width part. PoolSliceLive is only needed for this single row. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaPoolAlloc0
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListKeys
  AguaLArenaUniverseListTables AguaLArenaTypedLsStore AguaLArenaTypedStoreProjection
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLFrontIdGet
  AguaLPendingExprRows AguaLPendingTempHandles AguaLPendingPromoteCopy
  AguaLPendingTempListRead AguaLPendingTempListTyped AguaLPendingTempListAfterPiTier
  AguaLPendingTempListAfterPiArm AguaLPendingTempListPiLeaves AguaLPendingTempListPiResult
  AguaLPendingTempListPiWalk AguaLPendingTempListPiLocate AguaLPendingTempListPiSource
  AguaCheckerSourcePart029 AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceLoads
  AguaLAbiLayout AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas AguaLArenaSlots
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaPoolPrefix AguaLArenaPoolAlloc0
  AguaLArenaPoolReadback AguaLArenaUniverseListPhysical AguaLArenaUniverseListKeys
  AguaLArenaUniverseListTables AguaLArenaTypedLsStore AguaLArenaTypedStoreProjection
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLFrontIdGet
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiRows.
Local Notation P := AguaCheckerSourceProgram.
Module E := AguaLPendingExprRows.
Module D := AguaLPendingTempListRead.
Module A := AguaLPendingTempListAfterPiArm.
Module R := AguaLPendingTempListPiResult.
Module V := AguaLPendingTempListPiWalk.
Module L := AguaLPendingTempListPiLeaves.
Module C := AguaLPendingPromoteCopy.
Local Opaque AguaCheckerSourceProgram abiFuelM exec invoke U W add mul ld64.
Definition cell m i j := field (constructorSchema CLevels) m (W 1) i (W j).
Definition Active m i := readWord m (tier0 1) (W 1) <> W 0 /\
  U i < U (count (constructorSchema CLevels) m (W 1)).
Lemma guards m h i :
  E.Tier h = W 1 ->
  evalC (E.Closed 0) (State m (localsInit [E.Tier h])) = Ok false ->
  evalC D.test (State m (localsInit [h;E.Tier h;i])) = Ok false ->
  Active m i.
Proof.
  intros Tier Open Count. split.
  - destruct (E.active m (E.Tier h) Open) as [Bad|On];[|exact On].
    rewrite Tier in Bad. apply (f_equal U) in Bad. rewrite one_unsigned,zero_unsigned in Bad.
    discriminate Bad.
  - rewrite Tier in Count.
    cbn [D.test evalC evalCmp evalE evalBin bind locals localsInit nth heap] in Count.
    destruct (ld64 m (tier0 1) (add (W 40) (W 1))) as [n|err] eqn:Size;
      cbn [bind] in Count;[|discriminate].
    injection Count as Bound.
    change (U i < U (readWord m (tier0 1) (add (W 40) (W 1)))).
    rewrite (front_id_ld64 _ _ _ _ Size). exact (proj1 (Z.leb_gt _ _) Bound).
Qed.
Theorem physical k s h vs :
  E.Tier h = W 1 ->
  invoke P (exec P k) "ls_node" [h] s = Ok (vs,s) ->
  Active (heap s) (E.Index h) /\
  vs = [cell (heap s) (E.Index h) 0;cell (heap s) (E.Index h) 1].
Proof.
  intros High Run.
  destruct (@invoke_body _ _ _ _ _ _ _ _ D.code Run) as (r & u & Body & Values & _).
  subst vs. destruct k as [|k];[rewrite exec_zero in Body;discriminate|].
  rewrite exec_unroll in Body. cbn [body AguaCheckerSourceFn0957] in Body.
  destruct (E.guard _ _ _ _ _ _ Body) as [_ A0].
  destruct (E.assign _ _ _ _ _ _ _ A0) as (v & Tier & B).
  change (Ok (E.Tier h) = Ok v) in Tier. injection Tier as Eq. subst v.
  destruct (E.assign _ _ _ _ _ _ _ B) as (i & Index & C0).
  change (Ok (E.Index h) = Ok i) in Index. injection Index as Eq. subst i.
  destruct (E.guard _ _ _ _ _ _ C0) as [Open Step].
  destruct (E.guard _ _ _ _ _ _ Step) as [Count Return].
  split;[exact (guards (heap s) h (E.Index h) High Open Count)|].
  rewrite (D.returned _ _ _ _ Return).
  cbn [heap locals setLoc Nat.eqb]. rewrite High. unfold cell,field,address. rewrite add_zero.
  reflexivity.
Qed.
Lemma live m src n : poolTier (poolTop m) = W 1 ->
  PoolSliceLive m src n -> C.SafeSlice m src n.
Proof.
  intros High [Below Life].
  pose proof (f_equal U High) as Tier. rewrite pool_tier_unsigned,one_unsigned in Tier.
  pose proof (Z.div_mod (U (poolTop m)) 1099511627776 ltac:(lia)) as Where.
  pose proof (Z.mod_pos_bound (U (poolTop m)) 1099511627776 ltac:(lia)) as Part.
  right. destruct Life as [Low|[Big|Saved]].
  - lia.
  - right. lia.
  - left. unfold alloc0Q. destruct (alloc0Low _);assumption.
Qed.
Definition Payload m i := Forall R.Direct (universeListRecord m (W 1) i).
Lemma typed tb m i :
  UniverseListTierObserved (lsTableWords tb) m (W 1) -> Active m i -> Payload m i.
Proof.
  intros Rows [_ Count].
  destruct (AguaLPendingTempListTyped.encoded _ _ _ _ Rows Count) as (key & _ & Encoded).
  unfold Payload. rewrite Encoded.
  assert (Width : Forall Low (lsWords key)) by exact (encoded_words_fit key).
  apply Forall_forall. intros x InKey _. exact ((proj1 (Forall_forall _ _) Width) x InKey).
Qed.
Section Loaded.
Variables input pins : list X64Words.byte.
Local Notation At := (site abiFuelM (loaded input pins)).
Definition Selected k s i :=
  At "pls_arm" (Datatypes.S k) (Call [2%nat;3%nat] "ls_node" [Var 1]) s /\
  Low (locals s 1) /\ E.Tier (locals s 1) = W 1 /\ i = E.Index (locals s 1) /\
  invoke P (exec P k) "ls_node" [locals s 1] s =
    Ok ([cell (heap s) i 0;cell (heap s) i 1],s) /\
  poolTier (poolTop (heap s)) = W 1 /\ Active (heap s) i /\ cell (heap s) i 1 <> W 0.
Definition Rows := forall k s i, Selected k s i ->
  PoolSliceLive (heap s) (cell (heap s) i 0) (cell (heap s) i 1) /\ Payload (heap s) i.
Theorem typed_rows :
  (forall k s i, Selected k s i ->
    PoolSliceLive (heap s) (cell (heap s) i 0) (cell (heap s) i 1) /\
    exists tb, UniverseListTierObserved (lsTableWords tb) (heap s) (W 1)) -> Rows.
Proof.
  intros Source k s i Actual. destruct (Source _ _ _ Actual) as [Bounds [tb Table]].
  split;[exact Bounds|]. apply (typed _ _ _ Table).
  destruct Actual as (_ & _ & _ & _ & _ & _ & Valid & _). exact Valid.
Qed.
Theorem observed k start vs out n base :
  Rows -> n <> W 0 -> A.Origin input pins k start vs out n base ->
  V.Inputs k (locals start 0) (locals start 2) n base (heap start).
Proof.
  intros Source Nonempty (Path & Top & Len & _ & High & Room).
  destruct (AguaLPendingTempListPiLocate.origin _ _ _ _ Path)
    as [Cursor (s & values & Site & Narrow & Tier & Call & Heap & Src & Count)].
  destruct (physical _ _ _ _ Tier Call) as [Valid Result]. subst values.
  pose proof (proj1 (AguaLPendingTempListAfterPiTier.capacity input pins _ _ _ _ Path eq_refl)) as Small.
  set (i := E.Index (locals s 1)).
  assert (Start : locals start 2 = cell (heap s) i 0) by exact Src.
  assert (Length : n = cell (heap s) i 1) by (rewrite <- Len;exact Count).
  assert (ActiveTop : poolTop (heap s) = base) by (rewrite <- Heap,<- Cursor;exact Top).
  assert (Upper : poolTier (poolTop (heap s)) = W 1) by (rewrite ActiveTop;exact High).
  assert (Chosen : Selected k s i).
  { unfold Selected. refine (conj Site (conj Narrow (conj Tier (conj eq_refl
      (conj Call (conj Upper (conj Valid _))))))). rewrite <- Length. exact Nonempty. }
  destruct (Source _ _ _ Chosen) as [Live PayloadOK].
  rewrite <- Start,<- Length in Live.
  apply AguaLPendingTempListPiSource.inputs.
  - split;[exact Small|]. split.
    + rewrite Heap. exact (live _ _ _ Upper Live).
    + split;[rewrite <- ActiveTop;exact (proj1 Live)|exact (conj High Room)].
  - rewrite Heap,Start,Length. exact PayloadOK.
Qed.
Theorem inputs final : Rows -> L.Inputs input pins final.
Proof.
  intros Source k outputs args s replies t i o n start vs out base initial values after
    Path Args Run Insert End Space Nonempty Actual.
  exact (observed (Datatypes.S k) start vs out n base Source Nonempty (proj1 Actual)).
Qed.
End Loaded.
End AguaLPendingTempListPiRows.
Print Assumptions AguaLPendingTempListPiRows.physical
  AguaLPendingTempListPiRows.typed_rows AguaLPendingTempListPiRows.inputs.
