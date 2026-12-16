(** The reserved zero word is read from the checker's own pin array.
    The user parser reinitializes its ID space after the prelude. Its
    surviving zero binding proves that this same word denotes a live
    zero node in the heap that starts installation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaLPendingPinResources Syntax Frontend SourcePreludeParse
  SourcePreparation SourcePreparationUtf8Prefix SourceHoistDecodedIndex
  X64Words AguaL AguaLModeDispatch AguaLAbiLayout AguaLAbiInitialHeap
  AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
  AguaLArenaMemory AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLArenaNameLevelState AguaLArenaUniverseListRelation
  AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontAllFileFast
  AguaLPreparedSourceRows AguaLFrontUtf8State AguaLFrontPreludePrefix
  AguaLInvokeCallerFrame AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerCapacityStage AguaCheckerPinStage AguaCheckerFrontPresizedTenSource
  AguaCheckerReservedComplete AguaCheckerReservedFrontendFrames
  AguaCheckerModeCode AguaCheckerCallExecution AguaCheckerCompleteDriverExecution
  AguaCheckerPresizePrefix AguaCheckerEntryFrontendCalls AguaCheckerEntryAfterFrontend
  AguaCheckerEntryAcceptedInput AguaCheckerLoadedFrontendPrepareResources
  AguaCheckerPrepareCompletePins AguaLDriverSource AguaLDriverPhases
  AguaLPendingMarker AguaLPendingDriver AguaLPendingOriginDriver AguaLPendingReads
  AguaLPendingDecode AguaLPendingReady AguaLPendingLevelMemo
  AguaLPendingLqEntry AguaLPendingZeroHandle AguaLPendingFrontend
  AguaLPendingPhaseB AguaLPendingLoaded AguaLPendingLinked AguaLPendingSyntax
  AguaLPendingRichQueue AguaLPendingVisits AguaLPendingCoreCalls CachedPending.
Import ListNotations X64Words AguaL AguaLModeDispatch AguaLAbiLayout
  AguaLAbiInitialHeap AguaLCapacityStage AguaLPresizeTables AguaLPresizeFrame
  AguaLArenaMemory AguaLArenaLevelGraph AguaLArenaLevelPhysicalNodes
  AguaLArenaNameLevelState AguaLArenaUniverseListRelation
  AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
  AguaLFrontEightSourceState AguaLFrontTenSourceState AguaLFrontAllFileFast
  AguaLPreparedSourceRows AguaLFrontUtf8State AguaLFrontPreludePrefix
  AguaLInvokeCallerFrame SourceHoistDecodedIndex AguaLDriverSource
  AguaLDriverPhases AguaLPendingMarker AguaLPendingDriver AguaLPendingOriginDriver
  AguaLPendingLevelMemo AguaLPendingPhaseB AguaLPendingDecode AguaLPendingLoaded
  AguaLPendingRichQueue AguaLPendingCoreCalls.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingPhysicalZero.

Local Opaque AguaCheckerSourceProgram run exec invoke checkerTable checkerArenaTail
  checkerAfterFrontend checkerAfterPreparation SourcePreludeParse.state abiFuelM
  checkerCapacitySlots checkerPinROM physicalLevelView U W.

Lemma reserved input pins mode value fuel s values final :
  CapacitiesN checkerCapacitySlots (setGlobal (initialHeap checkerTable input pins) mode value) ->
  heap s = presizeTablesMem (setGlobal (initialHeap checkerTable input pins) mode value)
    243 5 28 30 ->
  pins = checkerPinROM ++ skipn (List.length checkerPinROM) pins ->
  invoke AguaCheckerSourceProgram (exec AguaCheckerSourceProgram fuel)
    "intern_reserved_pins" [] s = Ok (values,final) ->
  pinned (heap final) = W 0.
Proof.
  intros Caps Heap Prefix Run.
  pose proof (checker_presized_ten_source input pins mode value Caps) as Initial.
  cbn zeta in Initial. rewrite <- Heap in Initial.
  destruct Initial as (Before & _ & _ & Flag & _).
  assert (Input : bytes (heap s) 244 =
      checkerPinROM ++ skipn (List.length checkerPinROM) (bytes (heap s) 244)).
  { rewrite Heap. unfold presizeTablesMem. rewrite !presize_mem_bytes.
    exact Prefix. }
  destruct (checker_reserved_complete fuel _ _ _ _ _ _ s values final _ _ _ _
    Before Input Run) as (_ & names & levels & lists & graph & _ & _ & _ & _ &
      State & _ & _ & _ & Zero & _).
  destruct (checker_reserved_frame "intern_reserved_pins" fuel [] s values final
    checker_reserved_intern_reserved_pins_member Run) as (_ & _ & Same & _).
  destruct State as [[Shared _ _ _ _ _ _ _ _ _ _ _] _].
  exact (proj1 (AguaLPendingZeroHandle.canonical _ _ _ (state_levels _ _ _ Shared)
    (eq_trans Same Flag) Zero)).
Qed.

(** The result binds the physical fact and the prepared worker context
    to one [prepare_prelude] return, without identifying graph witnesses
    from different existential summaries. *)
Theorem prepared_pool input pins m count :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count ->
  exists user levels base,
    AguaLPendingPinResources.Resources base /\
    AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero.
Proof.
  intros Small [Phase [_ Pending]].
  assert (Size : Z.of_nat (List.length input) + 4 < wordModulus).
  { unfold halfModulus in Small. unfold wordModulus. lia. }
  pose proof (AguaLPendingOriginDriver.marker_list_distinct m count Pending) as Accepted.
  unfold phaseA in Phase.
  destruct (checker_entry_accepted_input input pins checkerMode (W 3) abiFuelM
    [W 0] [marker count] m Accepted Size Phase) as [records Lines].
  rewrite initial_octets in Lines.
  destruct (checker_arena_entry input pins checkerMode (W 3) abiFuelM [W 0] [marker count] m Phase)
    as (Caps & PinPrefix & k & signal & last & next & Fuel & Values & Final & Heap &
        Frame & Empty & ArenaTail).
  destruct (checker_entry_frontend_calls k next signal last ArenaTail)
    as (pinValues & reservedState & preludeValues & prelude & frontValues & front & PinRun &
        PreludeRun & FrontRun & Rest).
  pose proof (invoke_caller_frame AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "builtin_prelude" [] (setLocs reservedState [2%nat] pinValues) reservedState preludeValues prelude
    eq_refl PreludeRun) as PreludeCall.
  pose proof (invoke_caller_frame AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k)
    "front_run" [] (setLocs prelude [2%nat] preludeValues) (State (heap prelude) (locals reservedState))
    frontValues front eq_refl FrontRun) as UserCall.
  pose proof (presized input pins checkerMode (W 3) (heap next) Frame) as Start.
  pose proof (kept "intern_reserved_pins" _ _ _ _ _ input pins eq_refl PinRun Start) as PinOK.
  pose proof (kept "builtin_prelude" _ _ _ _ _ input pins eq_refl PreludeRun PinOK) as PreOK.
  pose proof (kept "front_run" _ _ _ _ _ input pins eq_refl FrontRun PreOK) as FrontOK.
  destruct (checker_loaded_frontend_prepare_resources input pins checkerMode (W 3) records
    k k k next pinValues reservedState preludeValues (State (heap prelude) (locals reservedState))
    frontValues (State (heap front) (locals reservedState)) Caps Heap PinPrefix Size Lines
    PinRun PreludeCall UserCall)
    as (PinValues & PreludeValues & FrontValues & names & levels & lists & graph &
        persistent & scratch & handles & nameHandles & levelHandles & raw & user &
        Fold & Utf8 & SourceState & Params & Arena & Flag & Marker & NameMemo &
        SeenMemo & Seen & Pins).
  subst frontValues.
  assert (SignalAccepted : retVal signal <> [W 1]) by (rewrite <- Values; exact Accepted).
  destruct (checker_after_frontend_success k (setLocs front [1%nat] [W 0])
    signal last SignalAccepted Rest)
    as (FrontZero & preparedValues & prepared & Prepare & Tail).
  destruct (kept "prepare_prelude" _ _ _ _ _ input pins eq_refl Prepare FrontOK)
    as [Array Zero].
  pose proof (utf8_decls _ _ Utf8) as Decoded.
  change (Related (st_decls raw) (st_decls SourcePreludeParse.state ++ st_decls user))
    in Decoded.
  destruct (SourcePreparationUtf8Prefix.prepare_rows (st_decls raw)
    (st_decls SourcePreludeParse.state) (st_decls user) Decoded)
    as (prefix & suffix & Rows & Length & Decode).
  assert (Count : U (readWord (heap front) (tier0 1) (W 240)) = Z.of_nat (List.length prefix)).
  { cbn [heap] in Marker. rewrite Marker, Length.
    change (U (W 11) = Z.of_nat (List.length SourcePreludeParse.declarations)).
    rewrite SourcePreludeParse.eleven_declarations, U_W. vm_compute. reflexivity. }
  destruct (checker_prepare_complete_pins names levels lists graph persistent scratch handles
    nameHandles levelHandles raw prefix suffix (fun _ => None) (fun _ => None) [] k
    (setLocs front [1%nat] [W 0]) preparedValues prepared SourceState Params
    ltac:(rewrite <- Rows; exact Arena) Flag Count NameMemo SeenMemo Seen Pins Prepare)
    as (PreparedValues & Locals & names' & Views & PreparedState & PreparedParams &
        PreparedArena & PreparedFlag & PreparedPins).
  subst preparedValues.
  assert (Pin : pinned (heap prepared) = W 0).
  { pose proof (reserved _ _ _ _ _ _ _ _ Caps Heap PinPrefix PinRun) as AtReserve.
    pose proof (AguaLPendingLqEntry.pin_call "builtin_prelude" _ _ _ _ _ eq_refl PreludeRun)
      as AtPrelude.
    pose proof (AguaLPendingLqEntry.pin_call "front_run" _ _ _ _ _ eq_refl FrontRun)
      as AtFront.
    pose proof (AguaLPendingLqEntry.pin_call "prepare_prelude" _ _ _ _ _ eq_refl Prepare)
      as AtPrepare.
    exact (eq_trans AtPrepare (eq_trans AtFront (eq_trans AtPrelude AtReserve))). }
  pose proof (AguaLPendingPinResources.prepared _ _ _ _ _ _ _ _ _ _ _ PreparedState) as PoolAt.
  destruct PreparedState as [[Shared _ _ _ _ Columns Expressions _ _ _ Table _] _].
  exists user,levels,(heap prepared). split; [exact PoolAt|]. split.
  - exists names',lists,graph,(SourcePreparation.prepare prefix suffix),k,signal,
      (setLocs prepared [2%nat] [W 0]),last.
    assert (Fit : Z.of_nat (List.length input) < wordModulus) by lia.
    split; [exact (fast _ _ _ Fit Lines Fold)|]. split; [exact Shared|].
    split; [exact (universe_list_store_observed lists _ (proj1 Columns))|].
    split; [exact Expressions|].
    split; [exact (source_rows user levels (heap prepared) _ Decode PreparedArena)|].
    split; [exact PreparedFlag|]. split; [exact PreparedPins|].
    split; [exact Zero|]. split; [exact Fuel|]. split; [exact Values|].
    split; [reflexivity|]. exact (conj (eq_sym Final) Tail).
  - rewrite Pin.
    exact (AguaLPendingZeroHandle.table_zero _ _ _ _ _ _ _ Fold Utf8 Table PreparedFlag).
Qed.

Theorem prepared input pins m count :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count ->
  exists user levels base,
    AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero.
Proof.
  intros Small Hand.
  destruct (prepared_pool _ _ _ _ Small Hand) as (user & levels & base & _ & Facts).
  exists user,levels,base. exact Facts.
Qed.

(** Keep the same prepared witness when identifying the aligned queue
    and discharging the worker's entry conditions. *)
Local Opaque queueOf preparedDecls CachedPending.walk.
Theorem reduce_pool input pins m count last :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PendingRun m count last ->
  exists user levels base entries,
    AguaLPendingPinResources.Resources base /\
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode fe, AguaLPendingReady.Remaining input m count last user levels base entries mode fe ->
      CachedPending.walk mode fe entries = inr tt.
Proof.
  intros Small Hand Run.
  destruct (prepared_pool _ _ _ _ Small Hand) as (user & levels & base & PoolAt & Ready & Zero).
  assert (Parse : Parsed input user).
  { destruct Ready as (names & lists & graph & ds & k & sig & first & final & ParsedAt & _).
    exact ParsedAt. }
  destruct (AguaLPendingLinked.handoff _ _ _ _ (AguaLPendingFrontend.ordered_handoff _ _ _ _ Small Hand) Hand)
    as (_ & Link & [_ Decode _] & _).
  pose proof (AguaLPendingSyntax.syntax _ _ _ _ Link) as Syntax.
  destruct (AguaLPendingRichQueue.translate _ _ _ _ Syntax)
    as (parsed & [Success _] & entries & Align & _).
  rewrite (proj1 Parse) in Success. injection Success as Id. subst parsed.
  exists user,levels,base,entries. split; [exact PoolAt|]. split; [exact Parse|]. split; [exact Ready|].
  split; [exact Zero|]. split; [exact Align|]. intros mode fe Rest.
  apply (AguaLPendingVisits.walk input m count (queueOf m (Z.to_nat (U count)))
    last user entries mode fe Syntax Run Align).
  intros j pc entry v g k s t Inside Here There Position Event.
  pose proof (Decode j Inside) as Dec. rewrite (nth_error_nth _ _ defaultPending Here) in Dec.
  rewrite queue_length in Inside.
  pose proof (AguaLPendingReady.source _ _ _ _ _ _ _ _ _ Hand Ready Inside Dec) as Read.
  destruct (Rest _ _ _ _ _ _ _ _ Inside Here There Position Ready Read Event)
    as (later & R & Growth & Cache & Core).
  refine (services R mode fe entry pc k v g (heap s) _ Core).
  intro Room. exact (AguaLPendingReady.start _ _ _ _ _ _ _ _ Read Position Growth (Cache Room)).
Qed.

Theorem reduce input pins m count last :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PendingRun m count last ->
  exists user levels base entries,
    Parsed input user /\ AguaLPendingReady.Prepared input user levels base m count /\
    physicalLevelView base (pinned base) = Some NodeZero /\
    aligned (preparedDecls user) (queueOf m (Z.to_nat (U count))) entries /\
    forall mode fe, AguaLPendingReady.Remaining input m count last user levels base entries mode fe ->
      CachedPending.walk mode fe entries = inr tt.
Proof.
  intros Small Hand Run.
  destruct (reduce_pool _ _ _ _ _ Small Hand Run)
    as (user & levels & base & entries & _ & Facts).
  exists user,levels,base,entries. exact Facts.
Qed.

End AguaLPendingPhysicalZero.
Print Assumptions AguaLPendingPhysicalZero.prepared_pool AguaLPendingPhysicalZero.reduce_pool
  AguaLPendingPhysicalZero.reserved AguaLPendingPhysicalZero.prepared
  AguaLPendingPhysicalZero.reduce.
