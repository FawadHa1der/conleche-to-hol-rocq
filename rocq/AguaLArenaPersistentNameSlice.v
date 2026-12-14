(** Successful allocation and copy of an EREC name slice whose words all
    take the tier-zero branch of promote_n. The source is below the old top.
    This proves the concrete bit test and memory behavior. Source liveness
    and the meaning of the represented names belong to the caller. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaWriteRecord AguaLArenaWriteRecordValue AguaLArenaLevelColumnCode AguaLErecAlloc AguaLErecAllocMeaning
  AguaLArenaPromotionList AguaLArenaPromotionFuel AguaLArenaPromotionSlice
  AguaCheckerSourcePart042.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory
  AguaLArenaWriteRecordValue AguaLArenaLevelColumnCode AguaLErecAlloc
  AguaLArenaPromotionList AguaLArenaPromotionFuel AguaLArenaPromotionSlice.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaPersistentNameSlice.

Definition top m := readWord m (tier0 1) (W 129).
Definition tierZeroWords m o count :=
  forall i, U o <= U i < U o + Z.of_nat count ->
    handleTierWord (readWord m (tier0 136) i) = W 0.
Definition copied m o after q count :=
  forall i j, U o <= U i < U o + Z.of_nat count -> U j - U q = U i - U o ->
    readWord after (tier0 136) j = readWord m (tier0 136) i.
Definition outside m q count after :=
  forall a x, a <> tier0 136 \/ U x < U q \/ U q + Z.of_nat count <= U x ->
    readWord after a x = readWord m a x.
Definition otherArrays m after :=
  forall a, a <> tier0 136 -> words after a = words m a.

Lemma header_load m :
  bound (W 129) (words m (tier0 1)) = true ->
  ld64 m (tier0 1) (W 129) = Ok (top m).
Proof.
  unfold bound, ld64, top, readWord, getD; intro Room; apply Z.ltb_lt in Room.
  rewrite getZ_word.
  destruct (nth_error (words m (tier0 1)) (Z.to_nat (U (W 129)))) eqn:At; [reflexivity|].
  apply nth_error_None in At; pose proof (U_range (W 129)); lia.
Qed.

Local Opaque U W add sub set64 ld64 bound.

(** The two unsigned abort guards follow from room for the whole interval.
    The header bound justifies both the load and the updated top store. *)
Theorem allocation_run p fuel m len :
  lookup p "erec_alloc" = Some allocFunction ->
  (0 < fuel)%nat ->
  bound (W 129) (words m (tier0 1)) = true ->
  capacity m < wordModulus -> U (top m) + U len <= capacity m ->
  run p fuel "erec_alloc" [len] m = Ok ([top m], allocated m (top m) len).
Proof.
  intros Code Fuel Header Small Room.
  assert (Length : U (len64 m (tier0 136)) = capacity m).
  { unfold len64, capacity; rewrite U_W; apply Z.mod_small; unfold capacity in Small; lia. }
  pose proof (U_range len); pose proof (U_range (top m)).
  assert (BaseOK : (U (len64 m (tier0 136)) <? U (top m)) = false).
  { apply Z.ltb_ge; lia. }
  assert (SizeOK : (U (sub (len64 m (tier0 136)) (top m)) <? U len) = false).
  { apply Z.ltb_ge; rewrite sub_unsigned, Length, Z.mod_small; lia. }
  destruct fuel as [|fuel]; [lia|].
  unfold run, invoke; rewrite Code.
  cbn [allocFunction body exec allocBody step evalC evalE evalCmp evalArgs bind
    locals localsInit nth heap setLoc setHeap Nat.eqb].
  rewrite (header_load m Header).
  cbn [bind heap locals setLoc localsInit nth Nat.eqb]; rewrite BaseOK.
  cbn [bind step evalC evalE evalCmp evalBin heap locals setLoc localsInit nth Nat.eqb].
  rewrite SizeOK.
  cbn [bind step evalE heap locals setLoc localsInit nth Nat.eqb].
  rewrite Header; reflexivity.
Qed.

Lemma promote_tier_zero p f h m :
  lookup p "promote_n" = Some AguaCheckerSourceFn1347 ->
  f <> W 0 -> handleTierWord h = W 0 ->
  run p 1 "promote_n" [f; h] m = Ok ([h], m).
Proof.
  intros Code Fuel Tier.
  unfold run, invoke; rewrite Code.
  cbn [AguaCheckerSourceFn1347 body exec step evalC evalE evalCmp evalArgs bind
    locals localsInit nth heap].
  rewrite (proj2 (X64Words.eqb_false f (W 0)) Fuel).
  cbn [bind step evalC evalE evalCmp locals localsInit nth].
  unfold handleTierWord in Tier; rewrite Tier, X64Words.eqb_refl; reflexivity.
Qed.

Local Transparent bound.
Local Opaque run readWord.

(** Build every child execution and retain the exact written interval.
    Each source read is below the current destination, even at the tail. *)
Lemma tier_zero_walk p f n m o q :
  lookup p "promote_n" = Some AguaCheckerSourceFn1347 ->
  f <> W 0 -> capacity m < wordModulus ->
  U o + Z.of_nat n <= U q -> U q + Z.of_nat n <= capacity m ->
  tierZeroWords m o n ->
  exists after, Walk p Names 1 f n m o q after /\
    otherArrays m after /\ outside m q n after /\ copied m o after q n.
Proof.
  intros Code Fuel; revert m o q.
  induction n as [|n IH]; intros m o q Small Source Room Tier.
  - exists m; split; [exact (@AguaLArenaPromotionFuel.empty p Names 1 f m o q)|].
    split; [intros a Different; reflexivity|split].
    + intros a x _; reflexivity.
    + intros i j Inside Offset; lia.
  - assert (NextO : U (add o (W 1)) = U o + 1) by
      (apply (advance o (capacity m)); lia).
    assert (NextQ : U (add q (W 1)) = U q + 1) by
      (apply (advance q (capacity m)); lia).
    set (v := readWord m (tier0 136) o).
    set (next := putResult m q [v]).
    assert (Size : capacity next = capacity m) by (unfold next; apply put_capacity).
    assert (Keep : forall i, U i < U q ->
      readWord next (tier0 136) i = readWord m (tier0 136) i).
    { intros i Earlier; unfold next, putResult.
      apply read_word_set64_index; intro Same; subst i; lia. }
    assert (Rest : tierZeroWords next (add o (W 1)) n).
    { intros i Inside; rewrite Keep by lia; apply Tier; lia. }
    destruct (IH next (add o (W 1)) (add q (W 1))
      ltac:(lia) ltac:(lia) ltac:(lia) Rest) as [after [Trace [Arrays [Frame Copy]]]].
    exists after; split.
    + apply (@AguaLArenaPromotionFuel.more p Names 1 f n m o q 1 [v] m after).
      * lia.
      * exact (promote_tier_zero p f v m Code Fuel (Tier o ltac:(lia))).
      * exact Trace.
    + split.
      { intros a Different. rewrite (Arrays a Different).
        unfold next, putResult. apply AguaLArenaWriteRecord.words_set64_other. exact Different. }
      split.
      * intros a x Other.
        rewrite (Frame a x) by (destruct Other as [Different|Range]; [left; exact Different|right; lia]).
        unfold next, putResult.
        destruct Other as [Different|Range]; [apply read_word_set64_other; exact Different|].
        assert (Different : q <> x) by (intro Same; subst x; lia).
        rewrite read_word_set64, (proj2 (X64Words.eqb_false q x) Different),
          !Bool.andb_false_r; reflexivity.
      * intros i j Inside Offset.
        destruct (Z.eq_dec (U i) (U o)) as [First|Later].
        -- assert (Ieq : i = o) by (apply U_injective; exact First).
           assert (Jeq : j = q) by (apply U_injective; lia).
           subst i j; rewrite (Frame (tier0 136) q) by (right; left; lia).
           unfold next, putResult; cbn [hd].
           apply read_word_here; unfold bound; apply Z.ltb_lt; change (U q < capacity m); lia.
        -- rewrite (Copy i j) by lia; apply Keep; lia.
Qed.

(** A successful concrete invocation without a Walk or nested success
    premise. The list preserves every word outside the fresh destination
    relative to the heap immediately after allocation. *)
Theorem persistent_name_slice p fuel m local f o len :
  lookup p "promote_slice" = Some AguaCheckerSourceFn1356 ->
  lookup p "erec_alloc" = Some allocFunction ->
  lookup p "promote_n_list" = Some AguaCheckerSourceFn1348 ->
  lookup p "promote_n" = Some AguaCheckerSourceFn1347 ->
  bound (W 129) (words m (tier0 1)) = true ->
  capacity m < wordModulus ->
  U o + U len <= U (top m) -> U (top m) + U len <= capacity m ->
  tierZeroWords m o (Z.to_nat (U len)) -> f <> W 0 ->
  (1 + Z.to_nat (U len) < fuel)%nat ->
  exists after,
    invoke p (exec p (Datatypes.S fuel)) "promote_slice" [W 0; f; o; len] (State m local) =
      Ok ([top m], State after local) /\
    U (top after) = U (top m) + U len /\
    (forall i, U i < U (top m) ->
      readWord after (tier0 136) i = readWord m (tier0 136) i) /\
    otherArrays (allocated m (top m) len) after /\
    outside (allocated m (top m) len) (top m) (Z.to_nat (U len)) after /\
    copied m o after (top m) (Z.to_nat (U len)).
Proof.
  intros Slice Alloc ListCode Element Header Small Source Room Tier Fuel Budget.
  set (n := Z.to_nat (U len)).
  assert (Length : U len = Z.of_nat n) by
    (unfold n; symmetry; apply Z2Nat.id; exact (proj1 (U_range len))).
  set (ready := allocated m (top m) len).
  assert (Size : capacity ready = capacity m).
  { unfold ready, capacity; rewrite (proj1 (AguaLErecAllocMeaning.frame m (top m) len)); reflexivity. }
  assert (Preserved : forall i, readWord ready (tier0 136) i = readWord m (tier0 136) i).
  { intro i; unfold ready, allocated; apply read_word_set64_other; discriminate. }
  assert (ReadyTier : tierZeroWords ready o n).
  { intros i Inside; rewrite Preserved; apply Tier; exact Inside. }
  destruct (tier_zero_walk p f n ready o (top m) Element Fuel
    ltac:(lia) ltac:(lia) ltac:(lia) ReadyTier) as [after [Trace [Arrays [Frame Copy]]]].
  exists after; split.
  - assert (Kind : sliceKind (W 0) = Names).
    { unfold sliceKind; rewrite X64Words.eqb_refl; reflexivity. }
    assert (Code : lookup p (listName (sliceKind (W 0))) = Some (listDecl (sliceKind (W 0)))).
    { rewrite Kind; exact ListCode. }
    rewrite (promote_slice_execution p fuel (State m local) (W 0) f o len Slice Code).
    cbn [heap locals]; rewrite (allocation_run p fuel m len Alloc ltac:(lia) Header Small Room).
    cbn [hd]; rewrite Kind; fold ready.
    rewrite (walk_sufficient p Names 1 f n ready o (top m) after Trace len fuel
      Length ltac:(lia) ltac:(lia) ltac:(lia) Budget); reflexivity.
  - split.
    + unfold top at 1.
      rewrite (Frame (tier0 1) (W 129)) by (left; discriminate).
      unfold ready, allocated; rewrite read_word_here by exact Header.
      rewrite add_unsigned, Z.mod_small; [reflexivity|].
      pose proof (U_range len); pose proof (U_range (top m)); lia.
    + split.
      * intros i Earlier; rewrite (Frame (tier0 136) i) by (right; left; exact Earlier).
        apply Preserved.
      * split; [exact Arrays|split; [exact Frame|]].
        intros i j Inside Offset; rewrite (Copy i j Inside Offset); apply Preserved.
Qed.

End AguaLArenaPersistentNameSlice.
Print Assumptions AguaLArenaPersistentNameSlice.allocation_run.
Print Assumptions AguaLArenaPersistentNameSlice.promote_tier_zero.
Print Assumptions AguaLArenaPersistentNameSlice.persistent_name_slice.
