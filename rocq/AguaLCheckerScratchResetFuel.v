(** Sufficient fuel for the literal scratch_reset(0), including the wrap
    path. Sequence components share the same interpreter fuel. Only the
    while back-edge spends another unit, so the largest block count
    suffices even when all nineteen loops run. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat
  ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceState
  AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowArithmetic
  AguaLArenaGrowZeroCode AguaLArenaGrowZeroMemory AguaLArenaGrowZeroRange
  AguaLArenaGrowZeroState AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetVacate AguaLArenaScratchResetFrame
  AguaLArenaScratchResetTail AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetNameControl
  AguaLArenaScratchResetSelectedArray.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceState
  AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaMemory AguaLArenaSchema
  AguaLArenaSlots AguaLArenaRelation AguaLArenaGrowArithmetic
  AguaLArenaGrowZeroCode AguaLArenaGrowZeroMemory AguaLArenaGrowZeroRange
  AguaLArenaGrowZeroState AguaLArenaScratchResetCode AguaLArenaScratchResetMemory
  AguaLArenaScratchResetVacate AguaLArenaScratchResetFrame
  AguaLArenaScratchResetTail AguaLArenaScratchResetInvoke
  AguaLArenaScratchResetPoolAccess AguaLArenaScratchResetNameControl
  AguaLArenaScratchResetSelectedArray.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import AguaCheckerSourceProgram AguaLCheckerNamePromotionReset
  AguaLArenaNamePromotionActualContext AguaLArenaHandle AguaLArenaTypedNameLevelStore
  AguaLArenaNameMemorySyntax AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNameRank AguaLArenaNamePromotionActualPost
  AguaLArenaScratchResetTyped.
Import AguaLCheckerNamePromotionReset AguaLArenaNamePromotionActualContext
  AguaLArenaHandle AguaLArenaTypedNameLevelStore AguaLArenaNameMemorySyntax
  AguaLArenaTypedNameProjection AguaLArenaTypedNameDenotation
  AguaLArenaTypedNamePromotionChecked AguaLArenaTypedNameRank AguaLArenaNamePromotionActualPost
  AguaLArenaScratchResetTyped.
Module AguaLCheckerScratchResetFuel.
Local Opaque AguaCheckerSourceProgram.

Definition scratchBlocks sa m :=
  U (evalBin BShr (slotCount sa m (W 1)) (W 2)).
Definition ScratchArrayReady m sa :=
  1 < Z.of_nat (List.length (words m (tierA sa (W 1)))) /\
  U (slotStart sa m (W 1)) + 8 * scratchBlocks sa m < wordModulus /\
  U (slotStart sa m (W 1)) + 8 * scratchBlocks sa m <=
    Z.of_nat (List.length (words m (tierA sa (W 1)))).

Fixpoint maxBlocks (arrays : list nat) m := match arrays with
  | [] => 0
  | sa :: rest => Z.max (scratchBlocks sa m) (maxBlocks rest m)
  end.
Definition scratchExtra m :=
  if U scratchLimit <=? U (readWord m (tier0 1) (W 62))
  then Z.to_nat (maxBlocks scratchSlots m) else O.
Definition ScratchResetReady m :=
  bound (W 62) (words m (tier0 1)) = true /\
  bound (W 0) (words m (tier0 62)) = true /\
  (U scratchLimit <= U (readWord m (tier0 1) (W 62)) ->
   forall sa, In sa scratchSlots -> ScratchArrayReady m sa).

Lemma scratch_layout_ready schema m :
  TierLayout schema m (W 1) -> ScratchArrayReady m (slotArray schema).
Proof.
  intros [Len [Positive [Multiple [Room _]]]].
  destruct (grow_arithmetic (slotCount (slotArray schema) m (W 1))
    (slotOffset (slotArray schema) m (W 1))
    (Z.of_nat (List.length (words m (tierA (slotArray schema) (W 1)))))
    Len Positive Multiple Room) as [_ [_ [Start [_ [_ [_ [Quarter Cover]]]]]]].
  pose proof (U_range (slotOffset (slotArray schema) m (W 1))) as Offset.
  unfold ScratchArrayReady, slotStart, scratchBlocks.
  rewrite Start, Quarter, Cover. unfold wordModulus. split; [lia|split; lia].
Qed.

Lemma scratch_max_bound arrays m sa :
  In sa arrays -> scratchBlocks sa m <= maxBlocks arrays m.
Proof.
  induction arrays as [|a rest IH]; intro Member; [contradiction|].
  cbn [maxBlocks]. destruct Member as [->|Later].
  - apply Z.le_max_l.
  - eapply Z.le_trans; [exact (IH Later)|apply Z.le_max_r].
Qed.

Lemma scratch_read_checked m a i :
  bound i (words m a) = true -> ld64 m a i = Ok (readWord m a i).
Proof.
  unfold bound, ld64, readWord, getD. intro Room. apply Z.ltb_lt in Room.
  rewrite getZ_word.
  destruct (nth_error (words m a) (Z.to_nat (U i))) eqn:At; [reflexivity|].
  apply nth_error_None in At. pose proof (U_range i). lia.
Qed.

Local Opaque U W add sub set64 ld64.
Lemma zero_stores_checked p k sa offsets tail s :
  (forall n, In n offsets ->
    bound (zeroAddressWord (locals s 7) n)
      (words (heap s) (tierA sa (locals s 0))) = true) ->
  step p k (zeroStatements sa offsets tail) s =
    step p k tail (setHeap s
      (zeroStoresMem sa (heap s) (locals s 0) (locals s 7) offsets)).
Proof.
  revert s. induction offsets as [|n ns IH]; intros s Room.
  - destruct s. reflexivity.
  - cbn [zeroStatements step]. rewrite zero_address_eval. cbn [evalE bind].
    rewrite (Room n (or_introl eq_refl)). cbn [bind].
    rewrite IH; [reflexivity|].
    intros j Member. cbn [setHeap heap locals]. unfold bound.
    rewrite size_set64. exact (Room j (or_intror Member)).
Qed.

Lemma zero_body_checked p k sa s :
  U (locals s 7) + 8 < wordModulus ->
  U (locals s 7) + 8 <= Z.of_nat (List.length (words (heap s) (tierA sa (locals s 0)))) ->
  step p k (growZeroBody sa) s = Ok (Normal, growZeroStep sa s).
Proof.
  intros Small Room. unfold growZeroBody.
  rewrite zero_stores_checked; [reflexivity|].
  intros n Member. change (In n (seq 0 8)) in Member. apply in_seq in Member.
  unfold bound. apply Z.ltb_lt. rewrite zero_address_value; lia.
Qed.

Local Opaque growZeroBody.
Theorem zero_loop_checked p fuel sa s :
  U (locals s 8) < Z.of_nat fuel ->
  U (locals s 7) + 8 * U (locals s 8) < wordModulus ->
  U (locals s 7) + 8 * U (locals s 8) <=
    Z.of_nat (List.length (words (heap s) (tierA sa (locals s 0)))) ->
  exists t, exec p fuel (growZeroLoop sa) s = Ok (Normal,t).
Proof.
  revert s. induction fuel as [|fuel IH]; intros s Fuel Small Room.
  - pose proof (U_range (locals s 8)). lia.
  - rewrite Nat2Z.inj_succ in Fuel.
    change (exists t, step p (exec p fuel) (growZeroLoop sa) s = Ok (Normal,t)).
    unfold growZeroLoop. cbn [step evalC evalE evalCmp bind].
    unfold X64Words.eqb. rewrite zero_unsigned.
    destruct (U (locals s 8) =? 0) eqn:Done; [exists s; reflexivity|].
    apply Z.eqb_neq in Done. pose proof (U_range (locals s 8)) as Count.
    cbn [bind]. rewrite (zero_body_checked p (exec p fuel) sa s ltac:(lia) ltac:(lia)).
    cbn [bind].
    change (exists t, exec p fuel (growZeroLoop sa) (growZeroStep sa s) = Ok (Normal,t)).
    assert (Dec : U (locals (growZeroStep sa s) 8) = U (locals s 8) - 1).
    { change (U (sub (locals s 8) (W 1)) = U (locals s 8) - 1).
      rewrite sub_unsigned, one_unsigned, Z.mod_small; lia. }
    pose proof (zero_step_cursor sa s ltac:(lia)) as Inc.
    apply IH.
    + lia.
    + lia.
    + rewrite (zero_step_other sa s 0%nat) by discriminate.
      change (U (locals (growZeroStep sa s) 7) + 8 * U (locals (growZeroStep sa s) 8)
        <= Z.of_nat (List.length (words
          (zeroStoresMem sa (heap s) (locals s 0) (locals s 7) zeroOffsets)
          (tierA sa (locals s 0))))).
      rewrite zero_stores_size. lia.
Qed.

Local Opaque growZeroLoop.
Lemma scratch_vac_checked p fuel sa s :
  ScratchArrayReady (heap s) sa -> scratchBlocks sa (heap s) <= Z.of_nat fuel ->
  exists t, exec p (Datatypes.S fuel) (scratchVacB sa) s = Ok (Normal,t).
Proof.
  intros [Header [Small Room]] Budget.
  assert (Off : bound (W 1) (words (heap s) (tierA sa (W 1))) = true).
  { unfold bound. apply Z.ltb_lt. rewrite one_unsigned. exact Header. }
  assert (Len : bound (W 0) (words (heap s) (tierA sa (W 1))) = true).
  { unfold bound. apply Z.ltb_lt. rewrite zero_unsigned. lia. }
  change (exists t, step p (exec p fuel) (scratchVacB sa) s = Ok (Normal,t)).
  cbn [scratchVacB step evalE bind setLoc heap locals Nat.eqb].
  rewrite (scratch_read_checked _ _ _ Off). cbn [bind evalBin setLoc heap locals Nat.eqb].
  rewrite (scratch_read_checked _ _ _ Len). cbn [bind evalBin setLoc heap locals Nat.eqb].
  set (ready := setLoc (setLoc (setLoc s 0 (W 1)) 7 (slotStart sa (heap s) (W 1)))
    8 (evalBin BShr (slotCount sa (heap s) (W 1)) (W 2))).
  change (exists t, exec p (Datatypes.S fuel) (growZeroLoop sa) ready = Ok (Normal,t)).
  apply zero_loop_checked; [|exact Small|exact Room].
  change (scratchBlocks sa (heap s) < Z.of_nat (Datatypes.S fuel)).
  rewrite Nat2Z.inj_succ. lia.
Qed.

Local Opaque scratchVacB.
Lemma shifted_vac_checked p fuel sa s :
  ScratchArrayReady (heap s) sa -> scratchBlocks sa (heap s) <= Z.of_nat fuel ->
  exists t, exec p (Datatypes.S fuel) (mapS Datatypes.S (scratchVacB sa)) s = Ok (Normal,t).
Proof.
  intros Ready Budget. rewrite scratch_vac_shift.
  destruct (scratch_vac_checked p fuel sa (pullLocals scratchVacRename s) Ready Budget)
    as [source Run].
  pose proof (map_exec_correct p (Datatypes.S fuel) scratchVacRename
    scratch_vac_rename_injective (scratchVacB sa) (pullLocals scratchVacRename s) s
    (pull_renamed scratchVacRename s)) as Mapped.
  rewrite Run in Mapped.
  destruct (exec p (Datatypes.S fuel) (mapS scratchVacRename (scratchVacB sa)) s)
    as [[r t]|err]; cbn [MapResult] in Mapped; [|contradiction].
  destruct Mapped as [Signal _]. subst r. exists t. reflexivity.
Qed.

Lemma scratch_arrays_checked p fuel arrays s :
  NoDup arrays ->
  (forall sa, In sa arrays ->
    ScratchArrayReady (heap s) sa /\ scratchBlocks sa (heap s) <= Z.of_nat fuel) ->
  exists t, step p (exec p fuel) (mapS Datatypes.S (scratchVacS arrays)) s = Ok (Normal,t).
Proof.
  revert s. induction arrays as [|sa rest IH]; intros s Distinct Ready.
  - exists s. reflexivity.
  - inversion Distinct as [|head tail Outside TailDistinct]; subst.
    destruct (Ready sa (or_introl eq_refl)) as [Fits Budget].
    destruct (shifted_vac_checked p fuel sa s Fits Budget) as [mid Block].
    destruct (scratch_shifted_vac_block p (Datatypes.S fuel) sa s Normal mid Block)
      as [_ [Memory _]].
    change (step p (exec p fuel) (mapS Datatypes.S (scratchVacB sa)) s =
      Ok (Normal,mid)) in Block.
    cbn [scratchVacS mapS step]. rewrite Block. cbn [bind].
    apply IH; [exact TailDistinct|]. intros other Member.
    assert (Different : other <> sa) by (intro Same; subst other; contradiction).
    rewrite Memory. specialize (Ready other (or_intror Member)).
    unfold ScratchArrayReady, scratchBlocks, slotStart, slotCount, slotOffset, readWord.
    rewrite (scratch_vac_other_array other sa (heap s) Different). exact Ready.
Qed.


Local Opaque readWord scratchVac scratchSlots maxBlocks scratchBlocks.
Lemma scratch_head_checked p fuel s :
  ScratchResetReady (heap s) -> (scratchExtra (heap s) <= fuel)%nat ->
  exists t, step p (exec p fuel) scratchHead s = Ok (Normal,t).
Proof.
  intros [Ctl [_ Layout]] Budget. unfold scratchHead. cbn [step evalE bind].
  rewrite (scratch_read_checked _ _ _ Ctl).
  cbn [bind step evalC evalE evalCmp setLoc heap locals Nat.eqb].
  unfold scratchExtra in Budget.
  destruct (U scratchLimit <=? U (readWord (heap s) (tier0 1) (W 62))) eqn:Wrap;
    [|eexists; reflexivity].
  try rewrite Wrap in Budget. apply Z.leb_le in Wrap.
  set (first := setLoc s 1 (readWord (heap s) (tier0 1) (W 62))).
  assert (Ready : forall sa, In sa scratchSlots ->
    ScratchArrayReady (heap first) sa /\ scratchBlocks sa (heap first) <= Z.of_nat fuel).
  { intros sa Member. split; [exact (Layout Wrap sa Member)|].
    change (scratchBlocks sa (heap s) <= Z.of_nat fuel).
    pose proof (scratch_max_bound scratchSlots (heap s) sa Member). lia. }
  destruct (scratch_arrays_checked p fuel scratchSlots first scratch_slots_distinct Ready)
    as [mid Vac].
  destruct (scratch_vac_all p fuel scratchSlots first Normal mid Vac) as [_ [Mem _]].
  assert (Again : bound (W 62) (words (heap mid) (tier0 1)) = true).
  { rewrite Mem, scratch_vac_ctl. exact Ctl. }
  rewrite <- scratch_vac_source in Vac.
  cbn [step]. subst first. rewrite Vac.
  cbn [bind step evalE]. rewrite Again. eexists. reflexivity.
Qed.

Lemma scratch_count_indices : Forall (fun i => 0 <= i <= 62) scratchCounts.
Proof. unfold scratchCounts. repeat (apply Forall_cons; [lia|]). constructor. Qed.

Lemma scratch_controls_checked p k controls tail s :
  Forall (fun i => 0 <= i <= 62) controls ->
  bound (W 62) (words (heap s) (tier0 1)) = true ->
  step p k (scratchZeroCtl controls tail) s =
    step p k tail (setHeap s (scratchZeroCtlMemory controls (heap s))).
Proof.
  intros Indices. revert s. induction Indices as [|i rest Index Rest IH]; intros s Ctl.
  - destruct s. reflexivity.
  - cbn [scratchZeroCtl step evalE bind].
    rewrite (scratch_ctl_small_index _ _ Index Ctl). cbn [bind].
    rewrite IH; [reflexivity|].
    cbn [setHeap heap]. unfold bound. rewrite size_set64. exact Ctl.
Qed.

Lemma scratch_finish_checked p k s :
  bound (W 0) (words (heap s) (tier0 1)) = true ->
  bound (W 0) (words (heap s) (tier0 62)) = true ->
  exists t, step p k scratchFinishTop s = Ok (Returned [W 0],t).
Proof.
  intros Ctl Pt. unfold scratchFinishTop. cbn [step evalC evalE evalCmp bind].
  destruct (negb (X64Words.eqb (locals s 0) (W 0))); cbn [step evalE bind].
  - rewrite Ctl. eexists. reflexivity.
  - rewrite (scratch_read_checked _ _ _ Pt). cbn [bind]. rewrite Ctl. eexists. reflexivity.
Qed.

Local Opaque scratchFinishTop.
Lemma scratch_top_checked p k s :
  bound (W 0) (words (heap s) (tier0 1)) = true ->
  bound (W 0) (words (heap s) (tier0 62)) = true ->
  exists t, step p k scratchTop s = Ok (Returned [W 0],t).
Proof.
  intros Ctl Pt. unfold scratchTop. cbn [step evalE bind].
  rewrite (scratch_read_checked _ _ _ Ctl).
  cbn [bind step evalC evalE evalCmp setLoc locals heap Nat.eqb].
  destruct (X64Words.eqb (evalBin BShr (readWord (heap s) (tier0 1) (W 0)) (W 40)) (W 0)).
  - cbn [step evalE bind setLoc heap locals Nat.eqb]. rewrite Pt. cbn [bind].
    apply scratch_finish_checked; cbn [setHeap setLoc heap]; unfold bound;
      rewrite size_set64; [exact Ctl|exact Pt].
  - cbn [step bind]. apply scratch_finish_checked; [exact Ctl|exact Pt].
Qed.

Local Opaque scratchTop scratchCounts.
Lemma scratch_tail_checked p k s :
  bound (W 62) (words (heap s) (tier0 1)) = true ->
  bound (W 0) (words (heap s) (tier0 62)) = true ->
  exists t, step p k scratchTail s = Ok (Returned [W 0],t).
Proof.
  intros Ctl Pt. unfold scratchTail.
  generalize scratch_count_indices. generalize scratchCounts as controls.
  intros controls Indices. cbn [step evalE bind].
  rewrite (scratch_read_checked _ _ _ Ctl).
  cbn [bind step evalE evalBin setLoc heap locals Nat.eqb]. rewrite Ctl.
  cbn [bind step evalE setLoc setHeap heap locals Nat.eqb].
  set (raised := set64 (heap s) (tier0 1) (W 62)
    (add (readWord (heap s) (tier0 1) (W 62)) scratchEpochStep)).
  assert (Flag : bound (W 1) (words raised (tier0 1)) = true).
  { unfold raised, bound. rewrite size_set64.
    exact (scratch_ctl_small_index _ 1 ltac:(lia) Ctl). }
  rewrite Flag. cbn [bind]. subst raised.
  rewrite scratch_controls_checked.
  - apply scratch_top_checked.
    + apply scratch_ctl62_top_room.
      cbn [setHeap setLoc heap]. unfold bound.
      rewrite (proj1 (scratch_zero_ctl_frame _ _)), !size_set64. exact Ctl.
    + cbn [setHeap setLoc heap]. unfold bound.
      rewrite (proj1 (scratch_zero_ctl_frame _ _)), !size_set64. exact Pt.
  - exact Indices.
  - cbn [setHeap setLoc heap]. unfold bound. rewrite !size_set64. exact Ctl.
Qed.

Local Opaque scratchHead scratchTail.
Theorem scratch_reset_sufficient p fuel s :
  lookup p "scratch_reset" = Some exactScratchReset ->
  ScratchResetReady (heap s) -> (scratchExtra (heap s) <= fuel)%nat ->
  invoke p (exec p (Datatypes.S fuel)) "scratch_reset" [W 0] s =
    Ok ([W 0],setHeap s (scratchResetMemory (heap s) (W 0))).
Proof.
  intros Code Ready Budget.
  set (initial := State (heap s) (localsInit [W 0])).
  destruct (scratch_head_checked p fuel initial Ready Budget) as [mid Head].
  destruct (scratch_head_success p fuel initial Normal mid Head) as [_ [Mem [Flag Ctl]]].
  cbn [initial heap locals localsInit nth] in Mem, Flag, Ctl.
  assert (Room : bound (W 62) (words (heap mid) (tier0 1)) = true).
  { rewrite Mem. unfold bound. rewrite scratch_pre_sizes. exact Ctl. }
  assert (Saved : bound (W 0) (words (heap mid) (tier0 62)) = true).
  { rewrite Mem. unfold bound. rewrite scratch_pre_sizes. exact (proj1 (proj2 Ready)). }
  destruct (scratch_tail_checked p (exec p fuel) mid Room Saved) as [last Tail].
  destruct (scratch_tail_success p (exec p fuel) mid (Returned [W 0]) last Tail)
    as [_ Last].
  unfold invoke. rewrite Code.
  change (bind (step p (exec p fuel) (Seq scratchHead scratchTail) initial)
    (fun rt => let '(signal,t) := rt in Ok (retVal signal, State (heap t) (locals s))) =
    Ok ([W 0],setHeap s (scratchResetMemory (heap s) (W 0)))).
  cbn [step]. rewrite Head. cbn [bind]. rewrite Tail. cbn [bind retVal].
  rewrite Last, Mem, Flag. reflexivity.
Qed.

Definition resetFuel m := Datatypes.S (scratchExtra m).
Definition resetFinal s := setHeap s (scratchResetMemory (heap s) (W 0)).

Theorem checker_reset_checked s :
  ScratchResetReady (heap s) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (resetFuel (heap s)))
    "scratch_reset" [W 0] s = Ok ([W 0], resetFinal s).
Proof.
  intro Ready. exact (scratch_reset_sufficient AguaCheckerSourceProgram
    (scratchExtra (heap s)) s checker_reset_code Ready (Nat.le_refl _)).
Qed.

Theorem checker_ordinary_reset s :
  bound (W 62) (words (heap s) (tier0 1)) = true ->
  bound (W 0) (words (heap s) (tier0 62)) = true ->
  U (readWord (heap s) (tier0 1) (W 62)) < U scratchLimit ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram 1)
    "scratch_reset" [W 0] s = Ok ([W 0], resetFinal s).
Proof.
  intros Ctl Pt Ordinary.
  apply (scratch_reset_sufficient AguaCheckerSourceProgram O s checker_reset_code).
  - split; [exact Ctl|split; [exact Pt|]]. intro Wrap. lia.
  - unfold scratchExtra. rewrite (proj2 (Z.leb_gt _ _) Ordinary). apply Nat.le_refl.
Qed.

(** Only the preceding promotion is conditional on an actual success.
    The reset call follows from the physical bounds in that middle heap. *)
Theorem checker_promote_with_reset promotionFuel hashes st rank memo h f
    state promotionValues middle :
  PNContext hashes st rank memo (heap state) -> NLive st h ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram promotionFuel)
    "promote_n" [f; encode h] state = Ok (promotionValues,middle) ->
  ScratchResetReady (heap middle) ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram (resetFuel (heap middle)))
    "scratch_reset" [W 0] middle = Ok ([W 0], resetFinal middle) /\
  exists nextMemo result after afterRank,
    nPromoteChecked hashes (Z.to_nat (U f)) memo st h = Some (nextMemo,result,after) /\
    PNActualPost hashes st rank h state promotionValues middle nextMemo result after afterRank /\
    ScratchResetTypedPost hashes after afterRank middle (resetFinal middle) /\
    persistent result = true /\
    (exists name, nDenote st h = Some name /\ nDenote (nDropScratch after) result = Some name /\
      denoteMemorySyntaxName (heap state) (Datatypes.S (nNodeCount st)) (encode h) = Some name /\
      denoteMemorySyntaxName (heap (resetFinal middle)) (Datatypes.S (nNodeCount (nDropScratch after)))
        (encode result) = Some name) /\
    (forall old, NLive st old -> persistent old = true ->
      nDenote (nDropScratch after) old = nDenote st old /\
      denoteMemorySyntaxName (heap (resetFinal middle)) (Datatypes.S (nNodeCount (nDropScratch after)))
        (encode old) = denoteMemorySyntaxName (heap state) (Datatypes.S (nNodeCount st)) (encode old)).
Proof.
  intros Context Live Promote Ready. pose proof (checker_reset_checked middle Ready) as Reset.
  split; [exact Reset|].
  exact (checker_promote_then_reset promotionFuel (resetFuel (heap middle)) hashes
    st rank memo h f state promotionValues middle [W 0] (resetFinal middle)
    Context Live Promote Reset).
Qed.
End AguaLCheckerScratchResetFuel.
Print Assumptions AguaLCheckerScratchResetFuel.scratch_reset_sufficient.
Print Assumptions AguaLCheckerScratchResetFuel.checker_ordinary_reset.
Print Assumptions AguaLCheckerScratchResetFuel.checker_promote_with_reset.
