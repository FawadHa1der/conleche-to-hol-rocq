(** On a loaded handoff the EREC length bound follows from the ABI.
    Recover the exact suffix after each append, including compaction.
    Decoding at installation and promotion is distinct from preserving
    the resulting group through that suffix. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLBcePostContract AguaLBcePost
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLAbiLayout AguaLAbiInitialHeap
  AguaLDriverPhases AguaLFrontIdGet AguaLInstallFoldOrdered
  AguaCheckerSourceProgram AguaCheckerTable AguaCheckerAbi AguaCheckerModeCode
  AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls AguaCheckerEntryAfterFrontend
  AguaLPendingSomeFrame AguaLPendingDecode AguaLPendingMarker AguaLPendingPhaseB
  AguaLPendingDriver AguaLPendingReads AguaLPendingOriginStep AguaLPendingOriginFold
  AguaLPendingOriginDriver AguaLPendingInstalled AguaLInstallDataFrame.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLBcePostContract AguaLBcePost
  AguaLErecAllocMeaning AguaLErecInitializedPool AguaLAbiLayout AguaLAbiInitialHeap
  AguaLDriverPhases AguaLInstallFoldOrdered AguaLPendingSomeFrame AguaLPendingDecode
  AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver AguaLPendingReads
  AguaLPendingOriginStep AguaLPendingOriginFold AguaLPendingOriginDriver AguaLPendingInstalled.
Open Scope string_scope.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLPendingInstalledFold.

Local Opaque AguaCheckerSourceProgram W U exec invoke checkerTable abiFuelM marker
  checkerAfterFrontend checkerAfterPreparation checkerArenaTail.

Lemma prior k name args s values t :
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) name args s =
    Ok (values,t) -> PoolSmall (heap t) -> PoolSmall (heap s).
Proof.
  intros Run Size.
  destruct (@invoke_sizes _ _ _ _ _ _ _ (fsound_exec AguaCheckerSourceProgram k) Run)
    as [_ [_ Length]].
  unfold PoolSmall in *. rewrite Length in Size. exact Size.
Qed.

Lemma handoff_size input pins m n : Handoff input pins m n -> PoolSmall m.
Proof.
  intros [Phase _]. unfold phaseA, run in Phase.
  destruct (invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram abiFuelM)
    "check_a" [W 0] (State (setGlobal (initialHeap checkerTable input pins) checkerMode (W 3))
      (localsInit []))) as [[vs t]|err] eqn:Run; cbn [bind] in Phase; [|discriminate].
  injection Phase as _ Heap. subst m.
  exact (call_pool _ _ _ _ _ _ _ Run (initial_pool checkerTable input pins checker_abi_table_valid)).
Qed.

Definition AtPush prepared final j i v g limit result :=
  exists fuel start returned mid,
    pendCount (heap start) = j /\ pendCount (heap mid) = Datatypes.S j /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
      "install_decl_step" [W (Z.of_nat i);v] start = Ok (returned,mid) /\
    Deferred fuel (W (Z.of_nat i)) v start returned mid g /\
    Decoded prepared (W (Z.of_nat i)) v (heap mid) g /\
    Stored (heap mid) j g (W (Z.of_nat i)) v /\
    Ordered AguaCheckerSourceProgram "install_decl_step" (Datatypes.S i) limit
      (hd (W 0) returned) (heap mid) result final.

Lemma pushed prepared lo hi acc m result final :
  Ordered AguaCheckerSourceProgram "install_decl_step" lo hi acc m result final ->
  AguaLInstallDataFrame.Frame prepared m ->
  PoolSmall final -> (Z.of_nat hi < wordModulus)%Z ->
  forall j, pendCount m <= j < pendCount final ->
    exists i g v, lo <= i < hi /\ Stored final j g (W (Z.of_nat i)) v /\
      AtPush prepared final j i v g hi result.
Proof.
  intro Order.
  assert (Back : PoolSmall final -> PoolSmall m).
  { induction Order as [n a first|n len a first fuel s values t r last Lt Begin Run Tail IH].
    - exact (fun H => H).
    - intro Small. rewrite <- Begin. exact (prior _ _ _ _ _ _ Run (IH Small)). }
  intros Rows Size Small. specialize (Back Size). clear Size.
  revert Small Back Rows. induction Order as [n a m|
    n limit a m fuel start values middle result last Less Begin Call Tail IH];
    intros Small Back Rows j Inside.
  - lia.
  - assert (EntryRows : AguaLInstallDataFrame.Frame prepared (heap start))
      by (rewrite Begin; exact Rows).
    pose proof Back as Valid. rewrite <- Begin in Valid.
    pose proof (call_pool _ _ _ _ _ _ _ Call Valid) as NextSize.
    destruct (Nat.lt_ge_cases j (pendCount (heap middle))) as [New|Old].
    + destruct (declaration _ _ _ _ _ _ Call) as [_ Change].
      rewrite Begin in Change.
      destruct Change as [Same|[Next (g & Read & Push)]]; [lia|].
      assert (Here : j = pendCount m) by lia. subst j.
      destruct (AguaLPendingOriginFold.ordered _ _ _ _ _ _ Tail Small)
        as (_ & _ & Keep & _).
      exists n,g,a. split; [lia|]. split; [apply Keep; [lia|exact Read]|].
      exists fuel,start,values,middle. split; [rewrite Begin; reflexivity|].
      exact (conj Next (conj Call (conj Push (conj
        (deferred _ _ _ _ _ _ _ _ EntryRows Valid Push) (conj Read Tail))))).
    + pose proof (AguaLInstallDataFrame.trans _ _ _ EntryRows
        (AguaLInstallDataFrame.preserved _ "install_decl_step" _ _ _ _ eq_refl Call)) as NextRows.
      destruct (IH Small NextSize NextRows j ltac:(lia)) as (i & g & v & Range & Rest).
      exists i,g,v. split; [lia|exact Rest].
Qed.

Definition InstallationHistory m count :=
  exists k s pinValues pinned limit acc folded packed compacted,
    abiFuelM = Datatypes.S k /\ pendCount (heap s) = 0 /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "intern_all_pins" [] s = Ok (pinValues,pinned) /\
    ld64 (heap pinned) (tier0 67) (W 0) = Ok limit /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "install_fold_go" [W 0;limit;W 0] (setLoc (setLocs pinned [2%nat] pinValues) 3 limit)
      = Ok ([acc],folded) /\
    invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
      "par_compact" [acc;locals folded 0] (setLocs folded [4%nat] [acc]) = Ok (packed,compacted) /\
    m = heap compacted /\
    pendCount m = Z.to_nat (U count) /\
    let len := Z.to_nat (U limit) in
    OrderedSlots m len /\
    forall j, j < Z.to_nat (U count) ->
      exists i g v, j <= i < len /\ i + pendCount m <= len + j /\
        Stored m j g (W (Z.of_nat i)) v /\ Later m j i /\
        AtPush (heap s) (heap folded) j i v g len acc /\
        (forall last, PendingRun m count last -> Called m g v).

Theorem history input pins m count :
  Handoff input pins m count -> InstallationHistory m count.
Proof.
  intro Hand. pose proof (handoff_size _ _ _ _ Hand) as Capacity.
  destruct Hand as [Phase [_ [Header Small]]].
  assert (Accepted : [marker count] <> [W 1]).
  { intro Eq. injection Eq as Same.
    pose proof (proj1 (marker_spec _ Small)) as High. rewrite Same in High.
    assert (One : U (W 1) = 1%Z) by (rewrite U_W; reflexivity).
    rewrite One in High. pose proof (U_range count). unfold halfModulus in *. lia. }
  unfold phaseA in Phase.
  destruct (checker_arena_entry _ _ _ _ _ _ _ _ Phase)
    as (_ & _ & k & sig & last & next & Fuel & Values & Final & _ & Frame & _ & Arena).
  destruct (checker_entry_frontend_calls _ _ _ _ Arena)
    as (pinValues & pinned & preludeValues & prelude & frontValues & front &
        PinRun & PreludeRun & FrontRun & Front).
  assert (Signal : retVal sig <> [W 1]) by (rewrite <- Values; exact Accepted).
  destruct (checker_after_frontend_success k (setLocs front [1%nat] frontValues) sig last Signal Front)
    as (_ & preparedValues & prepared & Prepare & Rest).
  pose proof (presized input pins _ _ (heap next) Frame) as Start.
  pose proof (kept "intern_reserved_pins" _ _ _ _ _ input pins eq_refl PinRun Start) as PinOK.
  pose proof (kept "builtin_prelude" _ _ _ _ _ input pins eq_refl PreludeRun PinOK) as PreOK.
  pose proof (kept "front_run" _ _ _ _ _ input pins eq_refl FrontRun PreOK) as FrontOK.
  destruct (kept "prepare_prelude" _ _ _ _ _ input pins eq_refl Prepare FrontOK)
    as [_ Zero].
  destruct (proj1 (AguaLPendingMarker.tail _ _ _ _ Rest))
    as (ps & ready & limit & acc & folded & packed & compacted & Intern & Read & Fold &
        Order & Compact & EndState).
  pose proof (unchanged_call "intern_all_pins" _ _ _ _ _ eq_refl Intern) as [Initial _].
  pose proof (unchanged_call "par_compact" _ _ _ _ _ eq_refl Compact) as Kept.
  assert (EndHeap : m = heap compacted) by (rewrite Final, EndState; reflexivity).
  assert (ZeroReady : pendCount (heap ready) = 0) by exact (eq_trans Initial Zero).
  assert (Bound : (Z.of_nat (Z.to_nat (U limit)) < wordModulus)%Z).
  { rewrite Z2Nat.id by exact (proj1 (U_range limit)). exact (proj2 (U_range limit)). }
  assert (Count : pendCount m = Z.to_nat (U count)).
  { unfold pendCount. rewrite (AguaLFrontIdGet.front_id_ld64 _ _ _ _ Header). reflexivity. }
  assert (Slots : OrderedSlots m (Z.to_nat (U limit))).
  { rewrite EndHeap. apply (same_slots (heap folded)); [exact Kept|].
    exact (from_empty _ _ _ _ Order Bound ZeroReady). }
  exists k,(setLocs prepared [2%nat] preparedValues),ps,ready,limit,acc,folded,packed,compacted.
  split; [exact Fuel|]. split; [exact Zero|]. split; [exact Intern|]. split; [exact Read|].
  split; [exact Fold|]. split; [exact Compact|]. split; [exact EndHeap|]. split; [exact Count|].
  split; [exact Slots|]. intros j Inside.
  assert (Index : j < pendCount m) by (rewrite Count; exact Inside).
  destruct (proj2 Slots j Index) as (i & g & v & Rank & Space & [Entry _] & After).
  exists i,g,v. split; [exact Rank|]. split; [exact Space|]. split; [exact Entry|].
  split; [exact After|]. split.
  - rewrite EndHeap in Capacity, Entry, Index.
    pose proof (prior _ _ _ _ _ _ Compact Capacity) as Size.
    destruct Kept as [Card Array]. cbn [setLocs setLoc heap] in Card, Array, Size.
    rewrite Card in Index. unfold Stored in Entry. rewrite Array in Entry.
    pose proof (AguaLInstallDataFrame.preserved _ "intern_all_pins" _ _ _ _ eq_refl Intern) as Rows.
    destruct (pushed _ _ _ _ _ _ _ Order Rows Size Bound j ltac:(lia))
      as (q & h & w & Range & Observed & At).
    destruct (unique_slot (heap folded) j g (W (Z.of_nat i)) v _ _ _ Entry Observed) as (G & Codes & V).
    apply (f_equal U) in Codes. rewrite !word_constant_value in Codes by lia.
    assert (Eq : i = q) by lia. subst q h w. exact At.
  - intros final Run. destruct (pending_reads _ _ _ Run) as [_ [_ Calls]].
    exact (position_call _ _ _ _ _ Entry (Calls j Inside)).
Qed.

End AguaLPendingInstalledFold.
Print Assumptions AguaLPendingInstalledFold.history.
