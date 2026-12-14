(** The three promote_slice arms agree on tier-zero words. At the
    interpreter depth used for each element of the short walk, the
    scratch path cannot return: it would have to finish a memo call
    with zero fuel. This gives one common walk for all three arms. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaLevelColumnCode
  AguaLArenaPromotionList AguaLArenaPromotionFuel AguaLArenaPromotionSlice
  AguaLArenaPersistentNameSlice AguaLCheckerPersistentNameSlice
  AguaLErecAlloc AguaLErecAllocMeaning AguaLErecGraphFrame
  AguaCheckerErecAlloc AguaCheckerSourcePart041 AguaCheckerSourcePart042
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaLevelColumnCode
  AguaLArenaPromotionList AguaLArenaPromotionFuel AguaLArenaPromotionSlice
  AguaLArenaPersistentNameSlice AguaLCheckerPersistentNameSlice AguaLErecAlloc.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLCheckerPersistentSlices.

Definition elementDecl k := match k with
  | Names => AguaCheckerSourceFn1347
  | Levels => AguaCheckerSourceFn1343
  | Expressions => AguaCheckerSourceFn1340
  end.
Lemma checker_element k :
  lookup AguaCheckerSourceProgram (elementName k) = Some (elementDecl k).
Proof. destruct k; vm_compute; reflexivity. Qed.
Lemma checker_list k :
  lookup AguaCheckerSourceProgram (listName k) = Some (listDecl k).
Proof. destruct k; vm_compute; reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram U W readWord.
Lemma element_return k m f h :
  f <> W 0 -> handleTierWord h = W 0 ->
  run AguaCheckerSourceProgram 1 (elementName k) [f; h] m = Ok ([h],m).
Proof.
  intros Fuel Tier. unfold run, invoke. rewrite checker_element.
  unfold handleTierWord in Tier.
  destruct k;
    cbn [elementDecl AguaCheckerSourceFn1347 AguaCheckerSourceFn1343 AguaCheckerSourceFn1340
         body exec step evalC evalE evalCmp evalArgs bind locals localsInit nth heap];
    rewrite (proj2 (X64Words.eqb_false f (W 0)) Fuel);
    cbn [bind step evalC evalE evalCmp locals localsInit nth];
    rewrite Tier, X64Words.eqb_refl; reflexivity.
Qed.

Lemma short_name_success cost m f h values after :
  f <> W 0 -> (cost <= 1)%nat ->
  run AguaCheckerSourceProgram cost (elementName Names) [f; h] m = Ok (values,after) ->
  handleTierWord h = W 0 /\ values = [h] /\ after = m.
Proof.
  intros Fuel Budget Call.
  unfold run, invoke in Call. rewrite checker_element in Call.
  destruct cost as [|[|cost]]; [discriminate| |lia].
  cbn [elementDecl AguaCheckerSourceFn1347 body exec step evalC evalE evalCmp evalArgs
       bind locals localsInit nth heap] in Call.
  rewrite (proj2 (X64Words.eqb_false f (W 0)) Fuel) in Call.
  cbn [bind step evalC evalE evalCmp locals localsInit nth] in Call.
  destruct (X64Words.eqb (handleTierWord h) (W 0)) eqn:Tier.
  - apply X64Words.eqb_spec in Tier. split; [exact Tier|].
    unfold handleTierWord in Tier. rewrite Tier, X64Words.eqb_refl in Call.
    injection Call as Values Memory; auto.
  - unfold handleTierWord in Tier. rewrite Tier in Call.
    cbn [bind step evalArgs evalE locals localsInit nth] in Call.
    unfold invoke in Call.
    destruct (lookup AguaCheckerSourceProgram "pn_find"); discriminate.
Qed.

Lemma change_arm k f n m o q after :
  f <> W 0 ->
  Walk AguaCheckerSourceProgram Names 1 f n m o q after ->
  Walk AguaCheckerSourceProgram k 1 f n m o q after.
Proof.
  intros Fuel Trace.
  induction Trace as [m o q|n m o q cost values mid after Budget Call Tail IH].
  - exact (@AguaLArenaPromotionFuel.empty AguaCheckerSourceProgram k 1 f m o q).
  - destruct (short_name_success cost m f _ values mid Fuel Budget Call)
      as [Tier [Values Heap]]. subst values mid.
    eapply AguaLArenaPromotionFuel.more with (cost := 1%nat);
      [lia|apply element_return; assumption|exact IH].
Qed.

Local Opaque exec invoke run.
Theorem checker_persistent_slice tag fuel m local f o len :
  bound (W 129) (words m (tier0 1)) = true ->
  capacity m < wordModulus ->
  U o + U len <= U (top m) -> U (top m) + U len <= capacity m ->
  tierZeroWords m o (Z.to_nat (U len)) ->
  f <> W 0 -> (1 + Z.to_nat (U len) < fuel)%nat ->
  exists after,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S fuel))
      "promote_slice" [tag; f; o; len] (State m local) = Ok ([top m], State after local) /\
    U (top after) = U (top m) + U len /\
    AguaLErecGraphFrame.Frame m after /\
    (forall i, U i < U (top m) -> readWord after (tier0 136) i = readWord m (tier0 136) i) /\
    outside (allocated m (top m) len) (top m) (Z.to_nat (U len)) after /\
    copied m o after (top m) (Z.to_nat (U len)).
Proof.
  intros Header Small Source Room Tier Fuel Budget.
  set (n := Z.to_nat (U len)).
  assert (Length : U len = Z.of_nat n) by
    (unfold n; symmetry; apply Z2Nat.id; exact (proj1 (U_range len))).
  set (ready := allocated m (top m) len).
  assert (Size : capacity ready = capacity m).
  { unfold ready, capacity; rewrite (proj1 (AguaLErecAllocMeaning.frame m (top m) len)); reflexivity. }
  assert (Preserved : forall i, readWord ready (tier0 136) i = readWord m (tier0 136) i).
  { intro i. apply (proj1 (proj2 (AguaLErecAllocMeaning.frame m (top m) len))). left; discriminate. }
  assert (ReadyTier : tierZeroWords ready o n).
  { intros i Inside; rewrite Preserved; apply Tier; exact Inside. }
  destruct (tier_zero_walk AguaCheckerSourceProgram f n ready o (top m)
    checker_promote_n_lookup Fuel ltac:(lia) ltac:(lia) ltac:(lia) ReadyTier)
    as [after [Trace [Arrays [Frame Copy]]]].
  assert (Execute : forall k,
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (Datatypes.S fuel))
      "promote_slice" [k; f; o; len] (State m local) = Ok ([top m], State after local)).
  { intro k.
    rewrite (promote_slice_execution _ fuel _ k f o len checker_promote_slice_lookup (checker_list _)).
    cbn [heap locals]. rewrite (allocation_run _ fuel m len checker_erec_alloc_lookup
      ltac:(lia) Header Small Room). cbn [hd]. fold ready.
    rewrite (walk_sufficient _ _ _ _ _ _ _ _ _ (change_arm (sliceKind k) _ _ _ _ _ _ Fuel Trace)
      len fuel Length ltac:(lia) ltac:(lia) ltac:(lia) Budget). reflexivity. }
  destruct (persistent_name_slice AguaCheckerSourceProgram fuel m local f o len
    checker_promote_slice_lookup checker_erec_alloc_lookup checker_promote_n_list_lookup
    checker_promote_n_lookup Header Small Source Room Tier Fuel Budget)
    as [m' [Actual [Top [Prefix [_ [Outside Copied]]]]]].
  rewrite (Execute (W 0)) in Actual. injection Actual as Same. subst m'.
  exists after. split; [apply Execute|]. split; [exact Top|].
  split; [exact (slice_frame m len after Arrays Frame)|]. auto.
Qed.
End AguaLCheckerPersistentSlices.
Print Assumptions AguaLCheckerPersistentSlices.checker_persistent_slice.
